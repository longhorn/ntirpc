/*
 * Copyright (c) 2013 Linux Box Corporation.
 * Copyright (c) 2013-2017 Red Hat, Inc. and/or its affiliates.
 * All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions
 * are met:
 * 1. Redistributions of source code must retain the above copyright
 *    notice, this list of conditions and the following disclaimer.
 * 2. Redistributions in binary form must reproduce the above copyright
 *    notice, this list of conditions and the following disclaimer in the
 *    documentation and/or other materials provided with the distribution.
 *
 * THIS SOFTWARE IS PROVIDED BY THE AUTHOR `AS IS'' AND ANY EXPRESS OR
 * IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES
 * OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED.
 * IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY DIRECT, INDIRECT,
 * INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT
 * NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
 * DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
 * THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
 * (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF
 * THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 */

#include "config.h"
#include <sys/cdefs.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/param.h>
#include <sys/poll.h>

#include <sys/un.h>
#include <sys/time.h>
#include <sys/uio.h>
#include <netinet/in.h>
#include <netinet/tcp.h>

#include <err.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <signal.h>
#include <misc/timespec.h>

#include <rpc/types.h>
#include <misc/portable.h>
#include <rpc/rpc.h>
#include <rpc/svc.h>
#include <rpc/svc_auth.h>

#include <intrinsic.h>
#include "rpc_com.h"
#include "clnt_internal.h"
#include "svc_internal.h"
#include "svc_xprt.h"
#include "rpc_dplx_internal.h"
#include <rpc/svc_rqst.h>
#include <rpc/xdr_ioq.h>
#include <getpeereid.h>
#include <misc/opr.h>
#include "svc_ioq.h"
#ifdef USE_TLS
#include "tls.h"
#endif

#define LAST_FRAG ((u_int32_t)(1 << 31))
#define LAST_FRAG_XDR_UNITS ((LAST_FRAG - 1) & ~(BYTES_PER_XDR_UNIT - 1))
#define MAXALLOCA (256)

/* Returns 0 on success, EWOULDBLOCK if would block, <0 on error */
static inline int
svc_ioq_flushv(SVCXPRT *xprt, struct xdr_ioq *xioq)
{
	struct msghdr msg;
	struct iovec *iov;
	struct xdr_vio *vio;
	ssize_t result;
	u_int32_t frag_header;
	u_int32_t fbytes;
	int error = 0;
	int frag_needed = 0;
	u_int32_t last_frag = 0;
	u_int32_t end, remaining, iov_count, vsize, isize;

	/* update the most recent data length, just in case */
	xdr_tail_update(xioq->xdrs);

	/* Some basic computations */
	end = XDR_GETPOS(xioq->xdrs);
	remaining = end - xioq->write_start;
	iov_count = XDR_IOVCOUNT(xioq->xdrs, xioq->write_start, remaining);
	vsize = (iov_count + 1) * sizeof(struct iovec);
	isize = iov_count * sizeof(struct xdr_vio);

	__warnx(TIRPC_DEBUG_FLAG_SVC_VC,
		"-------> %s: remaining %"PRIu32" write_start %"PRIu32
		" end %"PRIu32,
		__func__, remaining, xioq->write_start, end);

	memset(&msg, 0, sizeof(msg));

	if (end > (2 * LAST_FRAG_XDR_UNITS)) {
		/* This data will need to be 3 fragments */
		if (xioq->write_start < LAST_FRAG_XDR_UNITS) {
			fbytes = LAST_FRAG_XDR_UNITS - xioq->write_start;
		} else if (xioq->write_start < (2 * LAST_FRAG_XDR_UNITS)) {
			fbytes = (2 * LAST_FRAG_XDR_UNITS) - xioq->write_start;
		} else {
			fbytes = end - xioq->write_start;
			last_frag = LAST_FRAG;
		}
	} else if (end > LAST_FRAG_XDR_UNITS) {
		/* This data will need to be 2 fragments */
		if (xioq->write_start < LAST_FRAG_XDR_UNITS) {
			fbytes = LAST_FRAG_XDR_UNITS - xioq->write_start;
		} else {
			fbytes = end - xioq->write_start;
			last_frag = LAST_FRAG;
		}
	} else {
		fbytes = remaining;
		last_frag = LAST_FRAG;
	}

	if (unlikely(vsize > MAXALLOCA)) {
		iov = mem_alloc(vsize);
	} else {
		iov = alloca(vsize);
	}

	if (unlikely(isize > MAXALLOCA)) {
		vio = mem_alloc(isize);
	} else {
		vio = alloca(isize);
	}

	while (remaining > 0) {
		int i;
		int frag_hdr_size = 0;

		/* Note that there may be lots of re-walking the ioq to
		 * count the number of buffers or fill the buffers in the vio,
		 * unfortunately, any mechanism to try and avoid that would
		 * still have to re-walk the ioq, so we don't save THAT much
		 * by just recomputing in preparation for each attempt to send
		 * data. We could shortcut a little bit if we could estimate
		 * how many bytes would fit in a single iovec so that we
		 * don't walk more of the ioq than we need to. But that adds a
		 * lot of complexity, and just saves walking a linked list.
		 *
		 * A more relevant improvement here might actually be to use
		 * larger buffers than 8k. Optionally, when we do more to
		 * implement zero copy, the largest responses which are
		 * READ and READDIR will be adding a single buffer, or a small
		 * number of buffers to the ioq instead of copying into the
		 * 8k byte buffers.
		 */
		iov_count = XDR_IOVCOUNT(xioq->xdrs, xioq->write_start, fbytes);

		if (xioq->write_start == 0 ||
		    xioq->write_start == LAST_FRAG_XDR_UNITS ||
		    xioq->write_start == (2 * LAST_FRAG_XDR_UNITS)) {
			/* We need a fragment header, or to complete it. Look
			 * at xioq->frag_hdr_bytes_sent to know how many bytes
			 * of it we have sent so far.
			 */
			frag_needed = 1;
			frag_header = htonl((u_int32_t) (fbytes | last_frag));
			iov[0].iov_base = ((char *) &frag_header) +
						xioq->frag_hdr_bytes_sent;
			iov[0].iov_len = sizeof(frag_header) -
						xioq->frag_hdr_bytes_sent;
			frag_hdr_size = iov[0].iov_len;
			__warnx(TIRPC_DEBUG_FLAG_SVC_VC,
				"%s: %p fd %d iov[0].vio_head %p vio_length %z",
				__func__, xprt, xprt->xp_fd,
				iov[0].iov_base, iov[0].iov_len);
		}

		__warnx(TIRPC_DEBUG_FLAG_SVC_VC,
			"%s: %p fd %d msg_iov %p remaining %"PRIu32
			" fbytes %"PRIu32" iov_count %"PRIu32
			" write_start %"PRIu32" end %"PRIu32
			" frag_needed %d frag_hdr_size %d",
			__func__, xprt, xprt->xp_fd, msg.msg_iov,
			remaining, fbytes, iov_count,
			xioq->write_start, end, frag_needed, frag_hdr_size);

		/* Get an xdr_vio corresponding to the bytes of this fragment */
		if (!XDR_FILLBUFS(xioq->xdrs, xioq->write_start, vio, fbytes)) {
			__warnx(TIRPC_DEBUG_FLAG_ERROR,
				"%s() XDR_FILLBUFS failed", __func__);
			error = -1;
			break;
		}

		if (iov_count + frag_needed > PRESUMED_UIO_MAXIOV) {
			/* sendmsg can only take UIO_MAXIOV iovecs */
			iov_count = PRESUMED_UIO_MAXIOV - frag_needed;
		}

		/* Convert the xdr_vio to an iovec */
		for (i = 0; i < iov_count; i++) {
			iov[i + frag_needed].iov_base = vio[i].vio_head;
			iov[i + frag_needed].iov_len = vio[i].vio_length;
			__warnx(TIRPC_DEBUG_FLAG_SVC_VC,
				"%s: %p fd %d iov[%d].vio_head %p vio_length %z",
				__func__, xprt, xprt->xp_fd, i + frag_needed,
				iov[i + frag_needed].iov_base,
				iov[i + frag_needed].iov_len);
		}

		msg.msg_iov = iov;
		msg.msg_iovlen = iov_count + frag_needed;

again:
		XPRT_AUTO_TRACEPOINT(xprt, sendmsg, TRACE_DEBUG,
			"Calling sendmsg. remaining: {}, frag_needed: {}, "
			"iov_count: {}", remaining, frag_needed,
			iov_count);

		/* non-blocking write */
		errno = 0;

#ifdef USE_TLS
		result = svc_tls_send(xprt, &msg, MSG_DONTWAIT);
#else
		result = sendmsg(xprt->xp_fd, &msg, MSG_DONTWAIT);
#endif

		error = errno;

		__warnx((error == EWOULDBLOCK || error == EAGAIN || error == 0)
				? TIRPC_DEBUG_FLAG_SVC_VC
				: TIRPC_DEBUG_FLAG_ERROR,
			"%s: %p fd %d msg_iov %p sendmsg remaining %"
			PRIu32" result %ld error %s (%d)",
			__func__, xprt, xprt->xp_fd, msg.msg_iov,
			remaining, (long int) result,
			strerror(error), error);

		if (unlikely(result < 0)) {
			if (error == EWOULDBLOCK || error == EAGAIN) {
				/* Socket buffer full; don't destroy */
				error = EWOULDBLOCK;
				xioq->has_blocked = true;
			} else {
				error = result;
			}
			break;
		}

		if (result < frag_hdr_size) {
			/* We had a fragment headerr and didn't manage to send
			 * the entire thing. For example, we want to send 5 bytes data,
			 * i.e. ABCDE. The header size, i.e. frag_hdr_size, is 4.
			 * The first, we send 1 byte header, then frag_hdr_size
			 * substract result, and become 3. The second, we send the left 3
			 * bytes header and 2 bytes data, i.e. AB. So result is 5, then
			 * result substract frag_hdr_size, and become 2. And remaning
			 * substract result, and become 3. So next time, we send the
			 * remaining 3 bytes, i.e. CDE.
			 */
			xioq->frag_hdr_bytes_sent += result;
			iov[0].iov_base += result;
			iov[0].iov_len -= result;
			frag_hdr_size -= result;
			__warnx(TIRPC_DEBUG_FLAG_SVC_VC,
				"%s: %p fd %d iov[0].vio_head %p vio_length %z",
				__func__, xprt, xprt->xp_fd,
				iov[0].iov_base, iov[0].iov_len);
			/* Shortcut because we don't need to recompute the
			 * iovec.
			 */
			goto again;
		}

		/* At this point, the frag header must have been fully sent,
		 * go ahead and indicate that... Also deduct any fragment
		 * header bytes from result.
		 */
		xioq->frag_hdr_bytes_sent = sizeof(frag_header);
		result -= frag_hdr_size;
		frag_hdr_size = 0;

		/* Keep track of progress */
		remaining -= result;
		fbytes -= result;

		/* Keep track of progress in the xioq */
		xioq->write_start += result;

		if (fbytes == 0) {
			/* We completed sending a fragment. */
			xioq->frag_hdr_bytes_sent = 0;
			if (remaining > LAST_FRAG_XDR_UNITS) {
				fbytes = LAST_FRAG_XDR_UNITS;
			} else {
				fbytes = remaining;
			}
			frag_needed = 1;
		} else {
			frag_needed = 0;
		}
	} /* while */

	if (unlikely(vsize > MAXALLOCA))
		mem_free(iov, vsize);

	if (unlikely(isize > MAXALLOCA))
		mem_free(vio, isize);

	__warnx(TIRPC_DEBUG_FLAG_SVC_VC,
		"%s: %p fd %d returning %s (%d)",
		__func__, xprt, xprt->xp_fd, strerror(error), error);

	return error;
}

#define SVC_IOQ_BATCH_MAX 32
#define SVC_IOQ_BATCH_IOV_MAX 128
#define SVC_IOQ_ASYNC_THRESHOLD (32 * 1024)
#define SVC_IOQ_INLINE_BUDGET (128 * 1024)

/* Coalesce up to count queued xioq replies into a single sendmsg() syscall.
 * Returns 0 if all count items completed or partial progress made without
 * EWOULDBLOCK, EWOULDBLOCK if socket send buffer is full, or < 0 on fatal err.
 */
static int
svc_ioq_flushv_batch(SVCXPRT *xprt, struct xdr_ioq **batch, int count,
		     size_t *bytes_sent_out, int *completed_out)
{
	*bytes_sent_out = 0;
	*completed_out = 0;

#ifdef USE_TLS
	count = 1;
#endif

	/* Delegate multi-fragment (>2GiB) or huge-iovec first record to
	 * single-record svc_ioq_flushv.
	 */
	xdr_tail_update(batch[0]->xdrs);
	uint32_t end0 = XDR_GETPOS(batch[0]->xdrs);
	uint32_t rem0 = end0 - batch[0]->write_start;
	uint32_t iov0 = rem0 > 0
		? XDR_IOVCOUNT(batch[0]->xdrs, batch[0]->write_start, rem0) : 0;

#ifdef USE_TLS
	if (true) {
#else
	if (unlikely(end0 > LAST_FRAG_XDR_UNITS ||
		     iov0 + 1 > SVC_IOQ_BATCH_IOV_MAX)) {
#endif
		uint32_t prev_hdr = batch[0]->frag_hdr_bytes_sent;
		uint32_t prev_start = batch[0]->write_start;
		int rc = svc_ioq_flushv(xprt, batch[0]);

		if (rc == 0) {
			*bytes_sent_out = (sizeof(uint32_t) - prev_hdr) +
					  (end0 - prev_start);
			*completed_out = 1;
		} else if (rc == EWOULDBLOCK) {
			*bytes_sent_out =
				(batch[0]->frag_hdr_bytes_sent - prev_hdr) +
				(batch[0]->write_start - prev_start);
		}
		return rc;
	}

	struct iovec iov[SVC_IOQ_BATCH_IOV_MAX];
	struct xdr_vio vio[SVC_IOQ_BATCH_IOV_MAX];
	uint32_t frag_hdrs[SVC_IOQ_BATCH_MAX];
	uint32_t ends[SVC_IOQ_BATCH_MAX];
	int total_iov = 0;
	int used = 0;

	for (int k = 0; k < count; k++) {
		struct xdr_ioq *x = batch[k];

		xdr_tail_update(x->xdrs);
		uint32_t end = XDR_GETPOS(x->xdrs);

		if (unlikely(end > LAST_FRAG_XDR_UNITS))
			break;

		int hdr_needed =
			(x->frag_hdr_bytes_sent < (int)sizeof(uint32_t)) ? 1 : 0;
		uint32_t rem = end - x->write_start;
		uint32_t icnt =
			rem > 0 ? XDR_IOVCOUNT(x->xdrs, x->write_start, rem) : 0;

		if (total_iov + hdr_needed + (int)icnt > SVC_IOQ_BATCH_IOV_MAX)
			break;

		if (hdr_needed) {
			frag_hdrs[k] = htonl((uint32_t)(end | LAST_FRAG));
			iov[total_iov].iov_base =
				((char *)&frag_hdrs[k]) + x->frag_hdr_bytes_sent;
			iov[total_iov].iov_len =
				sizeof(uint32_t) - x->frag_hdr_bytes_sent;
			total_iov++;
		}

		if (rem > 0) {
			if (unlikely(!XDR_FILLBUFS(x->xdrs, x->write_start,
						   vio, rem))) {
				__warnx(TIRPC_DEBUG_FLAG_ERROR,
					"%s() XDR_FILLBUFS failed", __func__);
				return -1;
			}
			for (uint32_t i = 0; i < icnt; i++) {
				iov[total_iov].iov_base = vio[i].vio_head;
				iov[total_iov].iov_len = vio[i].vio_length;
				total_iov++;
			}
		}

		ends[k] = end;
		used++;
	}

	if (unlikely(total_iov == 0)) {
		*completed_out = used;
		return 0;
	}

	struct msghdr msg;

	memset(&msg, 0, sizeof(msg));
	msg.msg_iov = iov;
	msg.msg_iovlen = total_iov;

	ssize_t result;
	int error;

	do {
		errno = 0;
		result = sendmsg(xprt->xp_fd, &msg, MSG_DONTWAIT);
		error = errno;
	} while (unlikely(result < 0 && error == EINTR));

	if (unlikely(result < 0)) {
		if (error == EWOULDBLOCK || error == EAGAIN)
			return EWOULDBLOCK;
		return -1;
	}

	*bytes_sent_out = (size_t)result;
	size_t rem = (size_t)result;
	int completed = 0;

	for (int k = 0; k < used; k++) {
		struct xdr_ioq *x = batch[k];
		uint32_t end = ends[k];
		size_t hdr_rem = (x->frag_hdr_bytes_sent < (int)sizeof(uint32_t))
			? (size_t)(sizeof(uint32_t) - x->frag_hdr_bytes_sent)
			: 0;
		size_t body_rem = (size_t)(end - x->write_start);

		if (rem == 0 && (hdr_rem > 0 || body_rem > 0))
			break;

		if (rem < hdr_rem) {
			x->frag_hdr_bytes_sent += (int)rem;
			rem = 0;
			break;
		}
		x->frag_hdr_bytes_sent = sizeof(uint32_t);
		rem -= hdr_rem;

		if (rem < body_rem) {
			x->write_start += (uint32_t)rem;
			rem = 0;
			break;
		}
		x->write_start = end;
		rem -= body_rem;
		completed++;
	}

	*completed_out = completed;
	return 0;
}

static void
svc_ioq_purge_unlocked(SVCXPRT *xprt, struct poolq_head_s *q)
{
	struct poolq_entry *have;

	while ((have = TAILQ_FIRST(q)) != NULL) {
		struct xdr_ioq *xioq = _IOQ(have);

		TAILQ_REMOVE(q, have, q);
		XDR_DESTROY(xioq->xdrs);
		SVC_RELEASE(xprt, SVC_RELEASE_FLAG_NONE);
	}
}

/* Caller holds +1 active-drain owner SVC_REF(xprt) and transitioned
 * rec->send_state to SVC_SEND_ACTIVE under rec->writeq.qmutex.
 */
static void
svc_ioq_drain(SVCXPRT *xprt, bool from_send_pool)
{
	struct rpc_dplx_rec *rec = REC_XPRT(xprt);
	struct xdr_ioq *batch[SVC_IOQ_BATCH_MAX];
	struct poolq_head_s retired_q;
	size_t inline_sent = 0;
	int inline_calls = 0;
	bool destroy_xprt = false;

	TAILQ_INIT(&retired_q);

	for (;;) {
		int count = 0;
		struct poolq_entry *have;

		mutex_lock(&rec->writeq.qmutex);

		if (unlikely((xprt->xp_flags & SVC_XPRT_FLAG_DESTROYED) ||
			     !svc_work_pool.params.thrd_max)) {
			TAILQ_CONCAT(&retired_q, &rec->writeq.qh, q);
			rec->writeq.qcount = 0;
			rec->writeq_bytes = 0;
			rec->send_state = SVC_SEND_IDLE;
			mutex_unlock(&rec->writeq.qmutex);
			svc_ioq_purge_unlocked(xprt, &retired_q);
			break;
		}

		if (TAILQ_EMPTY(&rec->writeq.qh)) {
			rec->writeq_bytes = 0;
			rec->send_state = SVC_SEND_IDLE;
			mutex_unlock(&rec->writeq.qmutex);
			break;
		}

		if (!from_send_pool && inline_calls > 0 &&
		    inline_sent >= SVC_IOQ_INLINE_BUDGET &&
		    rec->writeq_bytes > SVC_IOQ_ASYNC_THRESHOLD) {
			rec->send_wpe.fun = svc_ioq_send_task;
			mutex_unlock(&rec->writeq.qmutex);
			/* Hand off active-drain owner SVC_REF to send pool */
			if (likely(work_pool_submit(&svc_send_work_pool,
						    &rec->send_wpe) == 0)) {
				return;
			}
			from_send_pool = true;
			continue;
		}

		TAILQ_FOREACH(have, &rec->writeq.qh, q) {
			batch[count++] = _IOQ(have);
			if (count >= SVC_IOQ_BATCH_MAX)
				break;
		}
		mutex_unlock(&rec->writeq.qmutex);

		size_t bytes_sent = 0;
		int completed = 0;
		int rc = svc_ioq_flushv_batch(xprt, batch, count,
					      &bytes_sent, &completed);
		inline_sent += bytes_sent;
		inline_calls++;

		mutex_lock(&rec->writeq.qmutex);
		rec->writeq_bytes = (rec->writeq_bytes > bytes_sent)
			? (rec->writeq_bytes - bytes_sent) : 0;

		for (int i = 0; i < completed; i++) {
			have = TAILQ_FIRST(&rec->writeq.qh);
			if (likely(have != NULL)) {
				TAILQ_REMOVE(&rec->writeq.qh, have, q);
				rec->writeq.qcount--;
				TAILQ_INSERT_TAIL(&retired_q, have, q);
			}
		}

		if (unlikely(rc < 0 ||
			     (xprt->xp_flags & SVC_XPRT_FLAG_DESTROYED))) {
			if (rc < 0)
				destroy_xprt = true;
			TAILQ_CONCAT(&retired_q, &rec->writeq.qh, q);
			rec->writeq.qcount = 0;
			rec->writeq_bytes = 0;
			rec->send_state = SVC_SEND_IDLE;
			mutex_unlock(&rec->writeq.qmutex);
			svc_ioq_purge_unlocked(xprt, &retired_q);
			break;
		}

		if (rc == EWOULDBLOCK) {
			int ev_rc = svc_rqst_evchan_write(xprt);

			if (unlikely(ev_rc != 0)) {
				destroy_xprt = true;
				TAILQ_CONCAT(&retired_q, &rec->writeq.qh, q);
				rec->writeq.qcount = 0;
				rec->writeq_bytes = 0;
				rec->send_state = SVC_SEND_IDLE;
				mutex_unlock(&rec->writeq.qmutex);
				svc_ioq_purge_unlocked(xprt, &retired_q);
				break;
			}
			rec->send_state = SVC_SEND_WAIT_EPOLL;
			mutex_unlock(&rec->writeq.qmutex);
			svc_ioq_purge_unlocked(xprt, &retired_q);
			break;
		}

		mutex_unlock(&rec->writeq.qmutex);
		svc_ioq_purge_unlocked(xprt, &retired_q);
	}

	if (unlikely(destroy_xprt))
		SVC_DESTROY(xprt);

	SVC_RELEASE(xprt, SVC_RELEASE_FLAG_NONE);
}

void
svc_ioq_send_task(struct work_pool_entry *wpe)
{
	struct rpc_dplx_rec *rec =
		opr_containerof(wpe, struct rpc_dplx_rec, send_wpe);

	svc_ioq_drain(&rec->xprt, true);
}

void
svc_ioq_write(SVCXPRT *xprt)
{
	struct rpc_dplx_rec *rec = REC_XPRT(xprt);
	bool start = false;

	mutex_lock(&rec->writeq.qmutex);
	if (rec->send_state == SVC_SEND_IDLE &&
	    !TAILQ_EMPTY(&rec->writeq.qh) &&
	    !(xprt->xp_flags & SVC_XPRT_FLAG_DESTROYED)) {
		rec->send_state = SVC_SEND_ACTIVE;
		SVC_REF(xprt, SVC_REF_FLAG_NONE);
		start = true;
	}
	mutex_unlock(&rec->writeq.qmutex);

	if (start)
		svc_ioq_drain(xprt, false);
}

static void
add_ioq_to_write_queue(SVCXPRT *xprt, struct xdr_ioq *xioq,
		       bool *start_drain, bool *offload_async)
{
	struct rpc_dplx_rec *rec = REC_XPRT(xprt);

	*start_drain = false;
	*offload_async = false;

	xdr_tail_update(xioq->xdrs);
	size_t msg_bytes = sizeof(uint32_t) + XDR_GETPOS(xioq->xdrs);

	mutex_lock(&rec->writeq.qmutex);
	if (unlikely(xprt->xp_flags & SVC_XPRT_FLAG_DESTROYED)) {
		mutex_unlock(&rec->writeq.qmutex);
		XDR_DESTROY(xioq->xdrs);
		return;
	}

	SVC_REF(xprt, SVC_REF_FLAG_NONE);
	TAILQ_INSERT_TAIL(&rec->writeq.qh, &(xioq->ioq_s), q);
	rec->writeq.qcount++;
	rec->writeq_bytes += msg_bytes;

	if (rec->send_state == SVC_SEND_IDLE) {
		rec->send_state = SVC_SEND_ACTIVE;
		SVC_REF(xprt, SVC_REF_FLAG_NONE);
		*start_drain = true;
		*offload_async = (rec->writeq_bytes > SVC_IOQ_ASYNC_THRESHOLD);
	}
	mutex_unlock(&rec->writeq.qmutex);
}

void
svc_ioq_write_now(SVCXPRT *xprt, struct xdr_ioq *xioq)
{
	bool start_drain, offload_async;

	add_ioq_to_write_queue(xprt, xioq, &start_drain, &offload_async);
	if (!start_drain)
		return;

	/* Offload replies > 32 KiB to svc_send_work_pool so RPC/FSAL worker
	 * threads immediately return to I/O processing while keeping small
	 * (<= 32 KiB) uncontended replies inline with zero context switch.
	 */
	if (offload_async) {
		struct rpc_dplx_rec *rec = REC_XPRT(xprt);

		rec->send_wpe.fun = svc_ioq_send_task;
		if (likely(work_pool_submit(&svc_send_work_pool,
					    &rec->send_wpe) == 0))
			return;
	}
	svc_ioq_drain(xprt, false);
}

void
svc_ioq_write_submit(SVCXPRT *xprt, struct xdr_ioq *xioq)
{
	bool start_drain, offload_async;

	add_ioq_to_write_queue(xprt, xioq, &start_drain, &offload_async);
	if (!start_drain)
		return;

	struct rpc_dplx_rec *rec = REC_XPRT(xprt);

	rec->send_wpe.fun = svc_ioq_send_task;
	if (unlikely(work_pool_submit(&svc_send_work_pool,
				      &rec->send_wpe) != 0)) {
		svc_ioq_drain(xprt, false);
	}
}
