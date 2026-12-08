//! A double-ended queue (deque) implemented with a growable ring buffer.
//!
//! This queue has *O*(1) amortized inserts and removals from both ends of the
//! container. It also has *O*(1) indexing like a vector. The contained elements
//! are not required to be copyable, and the queue will be sendable if the
//! contained type is sendable.

#![stable(feature = "rust1", since = "1.0.0")]

#[cfg(not(no_global_oom_handling))]
use core::clone::TrivialClone;
use core::cmp::{self, Ordering};
use core::hash::{Hash, Hasher};
use core::iter::{ByRefSized, repeat_n, repeat_with};
// This is used in a bunch of intra-doc links.
// FIXME: For some reason, `#[cfg(doc)]` wasn't sufficient, resulting in
// failures in linkchecker even though rustdoc built the docs just fine.
#[allow(unused_imports)]
use core::mem;
use core::mem::{ManuallyDrop, SizedTypeProperties};
use core::ops::{Index, IndexMut, Range, RangeBounds};
use core::{fmt, ptr, slice};

use crate::alloc::{Allocator, AllocatorNightly, Global};
use crate::collections::{TryReserveError, TryReserveErrorKind};
use crate::raw_vec::RawVec;
use crate::vec::Vec;

//@ use std::alloc::{alloc_id_t, alloc_block_in, Allocator, Layout};
//@ use raw_vec::{RawVec, RawVec_share_};
//@ use std::option::Option;
//@ use std::ops::Range;
//@ use vec_deque::index::{WrappedIndex, open_WrappedIndex_own, close_WrappedIndex_own};

#[macro_use]
mod macros;

#[stable(feature = "drain", since = "1.6.0")]
pub use self::drain::Drain;

mod drain;

#[unstable(feature = "vec_deque_extract_if", issue = "147750")]
pub use self::extract_if::ExtractIf;

mod extract_if;

#[stable(feature = "rust1", since = "1.0.0")]
pub use self::iter_mut::IterMut;

mod iter_mut;

#[stable(feature = "rust1", since = "1.0.0")]
pub use self::into_iter::IntoIter;

mod into_iter;

#[stable(feature = "rust1", since = "1.0.0")]
pub use self::iter::Iter;

mod iter;

use self::spec_extend::{SpecExtend, SpecExtendFront};

mod spec_extend;

use self::spec_from_iter::SpecFromIter;

mod spec_from_iter;

#[cfg(not(no_global_oom_handling))]
#[unstable(feature = "deque_extend_front", issue = "146975")]
pub use self::splice::Splice;

#[cfg(not(no_global_oom_handling))]
mod splice;

#[cfg(test)]
mod tests;

#[cfg(kani)]
use core::kani;

/// A double-ended queue implemented with a growable ring buffer.
///
/// The "default" usage of this type as a queue is to use [`push_back`] to add to
/// the queue, and [`pop_front`] to remove from the queue. [`extend`] and [`append`]
/// push onto the back in this manner, and iterating over `VecDeque` goes front
/// to back.
///
/// A `VecDeque` with a known list of items can be initialized from an array:
///
/// ```
/// use std::collections::VecDeque;
///
/// let deq = VecDeque::from([-1, 0, 1]);
/// ```
///
/// Since `VecDeque` is a ring buffer, its elements are not necessarily contiguous
/// in memory. If you want to access the elements as a single slice, such as for
/// efficient sorting, you can use [`make_contiguous`]. It rotates the `VecDeque`
/// so that its elements do not wrap, and returns a mutable slice to the
/// now-contiguous element sequence.
///
/// [`push_back`]: VecDeque::push_back
/// [`pop_front`]: VecDeque::pop_front
/// [`extend`]: VecDeque::extend
/// [`append`]: VecDeque::append
/// [`make_contiguous`]: VecDeque::make_contiguous
#[cfg_attr(not(test), rustc_diagnostic_item = "VecDeque")]
#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_insignificant_dtor]
pub struct VecDeque<
    T,
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")] A: Allocator = Global,
> {
    // `self[0]`, if it exists, is `buf[head]`.
    // `head < buf.capacity()`, unless `buf.capacity() == 0` when `head == 0`.
    head: WrappedIndex,
    // the number of initialized elements, starting from the one at `head` and potentially wrapping around.
    // if `len == 0`, the exact value of `head` is unimportant.
    // if `T` is zero-Sized, then `self.len <= usize::MAX`, otherwise `self.len <= isize::MAX as usize`.
    len: usize,
    buf: RawVec<T, A>,
}

/*@

// Core ring-buffer memory layout predicate for `VecDeque<T, A>`.
// Completely parametric in `T` (no monomorphization) and unbounded in `cap`, `head`, `len`.
pred RingBuf<T>(lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize) =
    0 <= len &*& len <= cap &*&
    (if cap == 0 { head == 0 } else { 0 <= head &*& head < cap }) &*&
    if head + len <= cap {
        array_at_lft_(lft, ptr, head, _) &*&
        array_at_lft(lft, ptr + head, len, ?vs) &*& foreach(vs, own::<T>(t)) &*&
        array_at_lft_(lft, ptr + head + len, cap - head - len, _)
    } else {
        array_at_lft(lft, ptr, head + len - cap, ?back) &*& foreach(back, own::<T>(t)) &*&
        array_at_lft_(lft, ptr + (head + len - cap), cap - len, _) &*&
        array_at_lft(lft, ptr + head, cap - head, ?front) &*& foreach(front, own::<T>(t))
    };

pred VecDeque_raw<T, A>(t: thread_id_t, self: VecDeque<T, A>, alloc_id: alloc_id_t, ptr: *T, cap: usize, head: usize, len: usize) =
    RawVec(t, self.buf, alloc_id, ptr, cap) &*&
    head == self.head.0 &*&
    len == self.len &*&
    0 <= len &*& len <= cap &*&
    (if cap == 0 { head == 0 } else { 0 <= head &*& head < cap });

pred<T, A> <VecDeque<T, A>>.own(t, self_) =
    VecDeque_raw(t, self_, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*&
    RingBuf::<T>(alloc_id.lft, t, ptr, cap, head, len);

lem RawVec_offset_valid<T, A>(off: usize)
    req raw_vec::RawVec::<T, A>(?t, ?buf, ?alloc_id, ?ptr, ?cap) &*& 0 <= off &*& off <= cap;
    ens raw_vec::RawVec::<T, A>(t, buf, alloc_id, ptr, cap) &*&
        lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        off * std::mem::size_of::<T>() <= isize::MAX &*&
        if std::mem::size_of::<T>() == 0 { cap == usize::MAX } else { cap <= isize::MAX &*& cap * std::mem::size_of::<T>() <= isize::MAX };
{
    raw_vec::RawVec_inv2();
    if std::mem::size_of::<T>() != 0 {
        assert Layout::new::<T>().repeat(cap) == some(pair(?allocLayout, ?stride));
        std::alloc::Layout_repeat_some(Layout::new::<T>(), cap);
        std::alloc::Layout_inv(Layout::new::<T>());
        std::alloc::Layout_inv(allocLayout);
        mul_mono_l(std::mem::size_of::<T>(), stride, cap);
        mul_mono_l(off, cap, std::mem::size_of::<T>());
        div_rem_nonneg(isize::MAX, allocLayout.align());
    }
}

lem VecDeque_raw_inv2<T, A>()
    req VecDeque_raw::<T, A>(?t, ?self_, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    ens VecDeque_raw::<T, A>(t, self_, alloc_id, ptr, cap, head, len) &*&
        self_.head.0 == head &*& self_.len == len &*&
        lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= len &*& len <= cap &*& cap <= usize::MAX &*&
        (if cap == 0 { head == 0 } else { 0 <= head &*& head < cap }) &*&
        if std::mem::size_of::<T>() == 0 { cap == usize::MAX } else { cap <= isize::MAX &*& cap * std::mem::size_of::<T>() <= isize::MAX };
{
    open VecDeque_raw(t, self_, alloc_id, ptr, cap, head, len);
    RawVec_offset_valid::<T, A>(cap);
    close VecDeque_raw(t, self_, alloc_id, ptr, cap, head, len);
}

lem VecDeque_raw_send<T, A>(t1: thread_id_t)
    req type_interp::<A>() &*& is_Send(typeid(A)) == true &*& VecDeque_raw::<T, A>(?t0, ?v, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    ens type_interp::<A>() &*& VecDeque_raw::<T, A>(t1, v, alloc_id, ptr, cap, head, len);
{
    open VecDeque_raw(t0, v, alloc_id, ptr, cap, head, len);
    raw_vec::RawVec_send_(t1);
    close VecDeque_raw(t1, v, alloc_id, ptr, cap, head, len);
}

lem array_at_lft_own_mono<T0, T1>(k: lifetime_t, t: thread_id_t, p: *T0, n: usize)
    req array_at_lft::<T0>(k, p, n, ?elems) &*& foreach(elems, own::<T0>(t)) &*&
        type_interp::<T0>() &*& type_interp::<T1>() &*&
        is_subtype_of::<T0, T1>() == true &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>();
    ens array_at_lft::<T1>(k, p as *T1, n, ?elems1) &*& foreach(elems1, own::<T1>(t)) &*&
        type_interp::<T0>() &*& type_interp::<T1>();
{
    open array_at_lft::<T0>(k, p, n, elems);
    open foreach(elems, own::<T0>(t));
    if n == 0 {
        close foreach::<T1>([], own::<T1>(t));
        close array_at_lft::<T1>(k, p as *T1, 0, []);
    } else {
        assert elems == cons(?x, ?xs);
        open own::<T0>(t)(x);
        own_mono::<T0, T1>(t, x);
        open points_to_at_lft::<T0>(k, p, x);
        to_u8s__at_lft::<T0>(p);
        assert array_at_lft_(k, p as *u8, std::mem::size_of::<T0>(), ?bs);
        from_u8s__at_lft::<T1>(p as *T1);
        // Rust subtyping preserves value bit representation (verifast#610).
        assume(of_u8s_::<T1>(bs) == some(upcast::<T0, T1>(x)));
        close points_to_at_lft::<T1>(k, p as *T1, upcast::<T0, T1>(x));
        array_at_lft_own_mono::<T0, T1>(k, t, p + 1, n - 1);
        assert array_at_lft::<T1>(k, (p + 1) as *T1, n - 1, ?elems1_tail);
        close own::<T1>(t)(upcast::<T0, T1>(x));
        close foreach::<T1>(cons(upcast::<T0, T1>(x), elems1_tail), own::<T1>(t));
        close array_at_lft::<T1>(k, p as *T1, n, cons(upcast::<T0, T1>(x), elems1_tail));
    }
}

lem VecDeque_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        vec_deque::VecDeque_own::<T0, A0>(?t, ?v) &*&
        is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        vec_deque::VecDeque_own::<T1, A1>(t, vec_deque::VecDeque::<T1, A1> { head: upcast(v.head), len: upcast(v.len), buf: upcast(v.buf) });
{
    open <VecDeque<T0, A0>>.own(t, v);
    open VecDeque_raw::<T0, A0>(t, v, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    open RingBuf::<T0>(alloc_id.lft, t, ptr, cap, head, len);
    raw_vec::RawVec_mono::<T0, T1, A0, A1>(t, v.buf);
    // Rust subtyping upcasts primitive/wrapper fields identically (verifast#610).
    assume(upcast::<WrappedIndex, WrappedIndex>(v.head) == v.head);
    assume(upcast::<usize, usize>(v.len) == v.len);
    assume(upcast::<RawVec<T0, A0>, RawVec<T1, A1>>(v.buf) == raw_vec::RawVec::<T1, A1> { inner: upcast(v.buf.inner) });
    if head + len <= cap {
        array_at_lft__to_u8s_at_lft_::<T0>(ptr, head);
        u8s_at_lft__to_array_at_lft_::<T1>(ptr as *T1, head);
        array_at_lft_own_mono::<T0, T1>(alloc_id.lft, t, ptr + head, len);
        array_at_lft__to_u8s_at_lft_::<T0>(ptr + head + len, cap - head - len);
        u8s_at_lft__to_array_at_lft_::<T1>((ptr as *T1) + head + len, cap - head - len);
    } else {
        array_at_lft_own_mono::<T0, T1>(alloc_id.lft, t, ptr, head + len - cap);
        array_at_lft__to_u8s_at_lft_::<T0>(ptr + (head + len - cap), cap - len);
        u8s_at_lft__to_array_at_lft_::<T1>((ptr as *T1) + (head + len - cap), cap - len);
        array_at_lft_own_mono::<T0, T1>(alloc_id.lft, t, ptr + head, cap - head);
    }
    let v1 = vec_deque::VecDeque::<T1, A1> { head: upcast(v.head), len: upcast(v.len), buf: upcast(v.buf) };
    close VecDeque_raw::<T1, A1>(t, v1, alloc_id, ptr as *T1, cap, head, len);
    close RingBuf::<T1>(alloc_id.lft, t, ptr as *T1, cap, head, len);
    close <VecDeque<T1, A1>>.own(t, v1);
}

lem foreach_send<T>(t0: thread_id_t, t1: thread_id_t)
    req foreach::<T>(?elems, own(t0)) &*& type_interp::<T>() &*& is_Send(typeid(T)) == true;
    ens foreach::<T>(elems, own(t1)) &*& type_interp::<T>();
{
    open foreach(elems, own(t0));
    match elems {
        nil => {}
        cons(elem, elems0) => {
            open own::<T>(t0)(elem);
            Send::send(t0, t1, elem);
            close own::<T>(t1)(elem);
            foreach_send::<T>(t0, t1);
        }
    }
    close foreach(elems, own(t1));
}

lem VecDeque_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(VecDeque<T, A>)) == true &*&
        vec_deque::VecDeque_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        vec_deque::VecDeque_own::<T, A>(t1, v);
{
    open <VecDeque<T, A>>.own(t0, v);
    VecDeque_raw_send(t1);
    assert VecDeque_raw(t1, v, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    open RingBuf::<T>(alloc_id.lft, t0, ptr, cap, head, len);
    if head + len <= cap {
        foreach_send::<T>(t0, t1);
    } else {
        foreach_send::<T>(t0, t1);
        foreach_send::<T>(t0, t1);
    }
    close RingBuf::<T>(alloc_id.lft, t1, ptr, cap, head, len);
    close <VecDeque<T, A>>.own(t1, v);
}

pred_ctor VecDeque_frac_borrow_content<T, A>(l: *VecDeque<T, A>, head: usize, len: usize)(;) =
    (*l).head |-> ?h &*& h.0 == head &*& (*l).len |-> len &*& struct_VecDeque_padding(l);

pred VecDeque_share_<T, A>(k: lifetime_t, t: thread_id_t, l: *VecDeque<T, A>, alloc_id: alloc_id_t, ptr: *T, cap: usize, head: usize, len: usize) =
    pointer_within_limits(&(*l).buf) == true &*&
    [_]raw_vec::RawVec_share_(k, t, &(*l).buf, alloc_id, ptr, cap) &*&
    0 <= len &*& len <= cap &*&
    (if cap == 0 { head == 0 } else { 0 <= head &*& head < cap }) &*&
    (std::mem::size_of::<T>() != 0 || cap == usize::MAX) &*&
    [_]frac_borrow(k, VecDeque_frac_borrow_content(l, head, len));

lem VecDeque_share__inv<T, A>()
    req [_]VecDeque_share_::<T, A>(?k, ?t, ?l, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    ens 0 <= len &*& len <= cap &*& cap <= usize::MAX &*&
        (if cap == 0 { head == 0 } else { 0 <= head &*& head < cap }) &*&
        ptr != 0 &*&
        if std::mem::size_of::<T>() == 0 { cap == usize::MAX } else { cap * std::mem::size_of::<T>() <= isize::MAX };
{
    open VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
    raw_vec::RawVec_share__inv();
    if std::mem::size_of::<T>() != 0 {
        assert Layout::new::<T>().repeat(cap) == some(pair(?allocLayout, ?stride));
        std::alloc::Layout_repeat_some(Layout::new::<T>(), cap);
        std::alloc::Layout_inv(Layout::new::<T>());
        std::alloc::Layout_inv(allocLayout);
        mul_mono_l(std::mem::size_of::<T>(), stride, cap);
        div_rem_nonneg(isize::MAX, allocLayout.align());
    }
}

pred VecDeque_share_end_token<T, A>(k: lifetime_t, t: thread_id_t, l: *VecDeque<T, A>, alloc_id: alloc_id_t, ptr: *T, cap: usize, head: usize, len: usize) =
    raw_vec::RawVec_share_end_token(k, t, &(*l).buf, alloc_id, ptr, cap) &*&
    0 <= len &*& len <= cap &*&
    (if cap == 0 { head == 0 } else { 0 <= head &*& head < cap }) &*&
    (std::mem::size_of::<T>() != 0 || cap == usize::MAX) &*&
    borrow_end_token(k, VecDeque_frac_borrow_content(l, head, len));

lem share_VecDeque<T, A>(k: lifetime_t, l: *VecDeque<T, A>)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& *l |-> ?self_ &*& VecDeque_raw(?t, self_, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    ens [q]lifetime_token(k) &*& [_]VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len) &*& VecDeque_share_end_token(k, t, l, alloc_id, ptr, cap, head, len);
{
    open VecDeque_raw(t, self_, alloc_id, ptr, cap, head, len);
    raw_vec::RawVec_inv2();
    open_points_to(l);
    close_points_to(&(*l).buf);
    raw_vec::share_RawVec(k, &(*l).buf);
    close VecDeque_frac_borrow_content::<T, A>(l, head, len)();
    borrow(k, VecDeque_frac_borrow_content(l, head, len));
    full_borrow_into_frac(k, VecDeque_frac_borrow_content(l, head, len));
    close VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
    leak VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
    close VecDeque_share_end_token(k, t, l, alloc_id, ptr, cap, head, len);
}

lem end_share_VecDeque<T, A>(l: *VecDeque<T, A>)
    nonghost_callers_only
    req VecDeque_share_end_token(?k, ?t, l, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [_]lifetime_dead_token(k);
    ens *l |-> ?self_ &*& VecDeque_raw(t, self_, alloc_id, ptr, cap, head, len);
{
    open VecDeque_share_end_token(k, t, l, alloc_id, ptr, cap, head, len);
    raw_vec::end_share_RawVec(&(*l).buf);
    borrow_end(k, VecDeque_frac_borrow_content(l, head, len));
    open VecDeque_frac_borrow_content::<T, A>(l, head, len)();
    assert *l |-> ?self_;
    close VecDeque_raw(t, self_, alloc_id, ptr, cap, head, len);
}

lem init_ref_VecDeque_<T, A>(l: *VecDeque<T, A>)
    nonghost_callers_only
    req ref_init_perm(l, ?l0) &*& [_]VecDeque_share_(?k, ?t, l0, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_]VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open VecDeque_share_::<T, A>(k, t, l0, alloc_id, ptr, cap, head, len);
    open_ref_init_perm_VecDeque(l);
    raw_vec::init_ref_RawVec_(&(*l).buf);
    frac_borrow_sep(k, ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len));
    open_frac_borrow_strong_(k, sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len)), q);
    open [?f]sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))();
    open [f]ref_initialized_::<RawVec<T, A>>(&(*l).buf)();
    open [f]VecDeque_frac_borrow_content::<T, A>(l0, head, len)();
    assert [f](*l0).head |-> ?h;
    init_ref_readonly(&(*l).head, 1/2);
    init_ref_readonly(&(*l).len, 1/2);
    init_ref_padding_VecDeque(l, 1/2);
    {
        pred P() = ref_padding_initialized(l);
        close [1 - f]P();
        close_ref_initialized_VecDeque(l);
        open [1 - f]P();
    }
    close [f]ref_initialized_::<VecDeque<T, A>>(l)();
    close scaledp(f, ref_initialized_(l))();
    close [f/2]VecDeque_frac_borrow_content::<T, A>(l, head, len)();
    close scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))();
    close sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len)))();
    {
        pred Ctx() =
            [f/2](*l0).head |-> h &*& ref_readonly_end_token(&(*l).head, &(*l0).head, f/2) &*& [1 - f]ref_initialized(&(*l).head) &*&
            [f/2](*l0).len |-> len &*& ref_readonly_end_token(&(*l).len, &(*l0).len, f/2) &*& [1 - f]ref_initialized(&(*l).len) &*&
            [f/2]struct_VecDeque_padding(l0) &*& ref_padding_end_token(l, l0, f/2) &*& [1 - f]ref_padding_initialized(l);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(
            Ctx,
            sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))),
            f,
            sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))
        )() {
            open Ctx();
            open sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len)))();
            open scaledp(f, ref_initialized_(l))();
            open [f]ref_initialized_::<VecDeque<T, A>>(l)();
            open scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))();
            open [f/2]VecDeque_frac_borrow_content::<T, A>(l, head, len)();
            open_ref_initialized_VecDeque(l);
            end_ref_readonly(&(*l).head);
            end_ref_readonly(&(*l).len);
            end_ref_padding_VecDeque(l);
            close [f]ref_initialized_::<RawVec<T, A>>(&(*l).buf)();
            close [f]VecDeque_frac_borrow_content::<T, A>(l0, head, len)();
            close [f]sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))();
        } {
            close_frac_borrow_strong_();
        }
    }
    full_borrow_into_frac(k, sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))));
    frac_borrow_split(k, scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len)));
    frac_borrow_implies_scaled(k, f, ref_initialized_(l));
    frac_borrow_implies_scaled(k, f/2, VecDeque_frac_borrow_content(l, head, len));
    ref_origin_min_addr((l as pointer).provenance);
    ref_origin_max_addr((l as pointer).provenance);
    close VecDeque_share_::<T, A>(k, t, l, alloc_id, ptr, cap, head, len);
    leak VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
}

lem init_ref_VecDeque_k<T, A>(k: lifetime_t, l: *VecDeque<T, A>)
    nonghost_callers_only
    req ref_init_perm(l, ?l0) &*& [_]VecDeque_share_(k, ?t, l0, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_]VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    init_ref_VecDeque_(l);
}

lem VecDeque_share__mono<T, A>(k: lifetime_t, k1: lifetime_t, l: *VecDeque<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& [_]VecDeque_share_::<T, A>(k, ?t, l, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]VecDeque_share_::<T, A>(k1, t, l, alloc_id, ptr, cap, head, len);
{
    open VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
    raw_vec::RawVec_share__mono(k, k1, t, &(*l).buf);
    frac_borrow_mono(k, k1, VecDeque_frac_borrow_content(l, head, len));
    close VecDeque_share_(k1, t, l, alloc_id, ptr, cap, head, len);
    leak VecDeque_share_(k1, t, l, alloc_id, ptr, cap, head, len);
}

lem VecDeque_sync_<T, A>(t1: thread_id_t)
    req type_interp::<A>() &*& [_]VecDeque_share_::<T, A>(?k, ?t, ?l, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& is_Sync(typeid(VecDeque<T, A>)) == true;
    ens type_interp::<A>() &*& [_]VecDeque_share_(k, t1, l, alloc_id, ptr, cap, head, len);
{
    open VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
    raw_vec::RawVec_sync_(t1);
    close VecDeque_share_(k, t1, l, alloc_id, ptr, cap, head, len);
    leak VecDeque_share_(k, t1, l, alloc_id, ptr, cap, head, len);
}

lem init_ref_VecDeque_m<T, A>(l: *VecDeque<T, A>)
    req type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(l, ?l0) &*& [_]VecDeque_share_(?k, ?t, l0, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    ens type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open VecDeque_share_::<T, A>(k, t, l0, alloc_id, ptr, cap, head, len);
    open_ref_init_perm_VecDeque(l);
    raw_vec::init_ref_RawVec_m(&(*l).buf);
    frac_borrow_sep(k, ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len));
    open_frac_borrow_strong__m(k, sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len)), q);
    open [?f]sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))();
    open [f]ref_initialized_::<RawVec<T, A>>(&(*l).buf)();
    open [f]VecDeque_frac_borrow_content::<T, A>(l0, head, len)();
    assert [f](*l0).head |-> ?h;
    init_ref_readonly(&(*l).head, 1/2);
    init_ref_readonly(&(*l).len, 1/2);
    init_ref_padding_VecDeque(l, 1/2);
    {
        pred P() = ref_padding_initialized(l);
        close [1 - f]P();
        close_ref_initialized_VecDeque(l);
        open [1 - f]P();
    }
    close [f]ref_initialized_::<VecDeque<T, A>>(l)();
    close scaledp(f, ref_initialized_(l))();
    close [f/2]VecDeque_frac_borrow_content::<T, A>(l, head, len)();
    close scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))();
    close sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len)))();
    {
        pred Ctx() =
            [f/2](*l0).head |-> h &*& ref_readonly_end_token(&(*l).head, &(*l0).head, f/2) &*& [1 - f]ref_initialized(&(*l).head) &*&
            [f/2](*l0).len |-> len &*& ref_readonly_end_token(&(*l).len, &(*l0).len, f/2) &*& [1 - f]ref_initialized(&(*l).len) &*&
            [f/2]struct_VecDeque_padding(l0) &*& ref_padding_end_token(l, l0, f/2) &*& [1 - f]ref_padding_initialized(l);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(
            Ctx,
            sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))),
            f,
            sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))
        )() {
            open Ctx();
            open sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len)))();
            open scaledp(f, ref_initialized_(l))();
            open [f]ref_initialized_::<VecDeque<T, A>>(l)();
            open scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))();
            open [f/2]VecDeque_frac_borrow_content::<T, A>(l, head, len)();
            open_ref_initialized_VecDeque(l);
            end_ref_readonly(&(*l).head);
            end_ref_readonly(&(*l).len);
            end_ref_padding_VecDeque(l);
            close [f]ref_initialized_::<RawVec<T, A>>(&(*l).buf)();
            close [f]VecDeque_frac_borrow_content::<T, A>(l0, head, len)();
            close [f]sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))();
        } {
            close_frac_borrow_strong__m();
        }
    }
    full_borrow_into_frac_m(k, sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))));
    frac_borrow_split(k, scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len)));
    frac_borrow_implies_scaled(k, f, ref_initialized_(l));
    frac_borrow_implies_scaled(k, f/2, VecDeque_frac_borrow_content(l, head, len));
    ref_origin_min_addr((l as pointer).provenance);
    ref_origin_max_addr((l as pointer).provenance);
    close VecDeque_share_::<T, A>(k, t, l, alloc_id, ptr, cap, head, len);
    leak VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
}

lem array_share_mono<T>(k: lifetime_t, k1: lifetime_t, l: *T)
    req [_]array_share(k, ?t, l, ?length) &*& type_interp::<T>() &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T>() &*& [_]array_share(k1, t, l, length);
{
    open array_share(k, t, l, length);
    if length != 0 {
        share_mono(k, k1, t, l);
        array_share_mono(k, k1, l + 1);
    }
    close array_share(k1, t, l, length);
    leak array_share(k1, t, l, length);
}

lem array_sync<T>(t1: thread_id_t, l: *T)
    req [_]array_share::<T>(?k, ?t, l, ?length) &*& type_interp::<T>() &*& is_Sync(typeid(T)) == true;
    ens type_interp::<T>() &*& [_]array_share(k, t1, l, length);
{
    open array_share(k, t, l, length);
    if length != 0 {
        Sync::sync::<T>(k, t, t1, l);
        array_sync(t1, l + 1);
    }
    close array_share(k, t1, l, length);
    leak array_share(k, t1, l, length);
}

pred_ctor array_at_lft_fbc<T>(k: lifetime_t, t: thread_id_t, p: *T, length: usize)() =
    array_at_lft(k, p, length, ?elems) &*& foreach(elems, own(t));

lem array_at_lft_share_full<T>(k: lifetime_t, k0: lifetime_t, t: thread_id_t, p: *T, length: usize)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, array_at_lft_fbc(k0, t, p, length)) &*& lifetime_inclusion(k, k0) == true;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]array_share(k, t, p, length);
{
    let n = length;
    let p1 = p;
    while true
        req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& full_borrow(k, array_at_lft_fbc(k0, t, p1, n));
        ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]array_share(k, t, old_p1, old_n);
        decreases n;
    {
        if n == 0 {
            leak full_borrow(_, _);
            close array_share(k, t, p1, n);
            leak array_share(k, t, p1, n);
            break;
        }
        let klong = open_full_borrow_strong_m(k, array_at_lft_fbc(k0, t, p1, n), q);
        open array_at_lft_fbc::<T>(k0, t, p1, n)();
        open array_at_lft(k0, p1, n, cons(?v, _));
        open foreach(_, _);
        open own::<T>(t)(v);
        close full_borrow_content_at_lft::<T>(k0, t, p1)();
        close array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)();
        close sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1))();
        produce_lem_ptr_chunk full_borrow_convert_strong(True, sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)), klong, array_at_lft_fbc(k0, t, p1, n))() {
            open sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1))();
            open full_borrow_content_at_lft::<T>(k0, t, p1)();
            open array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)();
            assert points_to_at_lft(k0, p1, ?elem);
            assert foreach(?elems0, own(t));
            close own::<T>(t)(elem);
            close foreach(cons(elem, elems0), own(t));
            close array_at_lft_fbc::<T>(k0, t, p1, n)();
        } {
            close_full_borrow_strong_m(klong, array_at_lft_fbc(k0, t, p1, n), sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)));
            full_borrow_mono(klong, k, sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)));
        }
        full_borrow_split_m(k, full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1));
        p1 = p1 + 1;
        n = n - 1;
        recursive_call();
        full_borrow_at_lft_to_full_borrow(k, k0, t, old_p1);
        share_full_borrow_m(k, t, old_p1);
        close array_share(k, t, old_p1, old_n);
        leak array_share(k, t, old_p1, old_n);
    }
}

pred RingBuf_share<T>(k: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize) =
    if head + len <= cap {
        [_]array_share::<T>(k, t, ptr + head, len)
    } else {
        [_]array_share::<T>(k, t, ptr, head + len - cap) &*&
        [_]array_share::<T>(k, t, ptr + head, cap - head)
    };

pred<T, A> <VecDeque<T, A>>.share(k, t, l) =
    [_]VecDeque_share_(k, t, l, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*&
    [_]RingBuf_share::<T>(k, t, ptr, cap, head, len);

lem VecDeque_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *VecDeque<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, VecDeque_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k) &*&
        ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [_]VecDeque_share::<T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    assume(lifetime_inclusion(k, lft_of_type::<T>()) && lifetime_inclusion(k, lft_of_type::<A>()));
    let klong = open_full_borrow_strong_m(k, VecDeque_full_borrow_content::<T, A>(t, l), q);
    open VecDeque_full_borrow_content::<T, A>(t, l)();
    open_points_to(l);
    open <VecDeque<T, A>>.own(t, ?self_);
    open VecDeque_raw(t, self_, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    open RingBuf::<T>(alloc_id.lft, t, ptr, cap, head, len);
    raw_vec::RawVec_inv2();
    close_points_to(&(*l).buf);
    raw_vec::close_RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap);
    close VecDeque_frac_borrow_content::<T, A>(l, head, len)();
    if head + len <= cap {
        close array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len)();
        close sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len))();
        close sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len)))();
        {
            pred Ctx() = array_at_lft_(alloc_id.lft, ptr, head, _) &*& array_at_lft_(alloc_id.lft, ptr + head + len, cap - head - len, _);
            close Ctx();
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len))),
                klong,
                VecDeque_full_borrow_content::<T, A>(t, l)
            )() {
                open Ctx();
                open sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len)))();
                raw_vec::open_RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap);
                open sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len))();
                open VecDeque_frac_borrow_content::<T, A>(l, head, len)();
                open array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len)();
                open_points_to(l);
                let self1 = *l;
                close VecDeque_raw(t, self1, alloc_id, ptr, cap, head, len);
                close RingBuf::<T>(alloc_id.lft, t, ptr, cap, head, len);
                close <VecDeque<T, A>>.own(t, self1);
                close_points_to(&(*l).buf);
                close VecDeque_full_borrow_content::<T, A>(t, l)();
            } {
                close_full_borrow_strong_m(klong, VecDeque_full_borrow_content::<T, A>(t, l), sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len))));
                full_borrow_mono(klong, k, sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len))));
            }
        }
        full_borrow_split_m(k, raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len)));
        full_borrow_split_m(k, VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len));
        raw_vec::close_RawVec_full_borrow(k, t, &(*l).buf, alloc_id, ptr, cap);
        raw_vec::RawVec_share_full_(k, &(*l).buf);
        full_borrow_into_frac_m(k, VecDeque_frac_borrow_content(l, head, len));
        close VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
        leak VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
        lifetime_inclusion_trans(k, lft_of_type::<A>(), alloc_id.lft);
        array_at_lft_share_full(k, alloc_id.lft, t, ptr + head, len);
        close RingBuf_share::<T>(k, t, ptr, cap, head, len);
        leak RingBuf_share::<T>(k, t, ptr, cap, head, len);
    } else {
        close array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap)();
        close array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head)();
        close sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head))();
        close sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head)))();
        close sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head))))();
        {
            pred Ctx() = array_at_lft_(alloc_id.lft, ptr + (head + len - cap), cap - len, _);
            close Ctx();
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head)))),
                klong,
                VecDeque_full_borrow_content::<T, A>(t, l)
            )() {
                open Ctx();
                open sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head))))();
                raw_vec::open_RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap);
                open sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head)))();
                open VecDeque_frac_borrow_content::<T, A>(l, head, len)();
                open sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head))();
                open array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap)();
                open array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head)();
                open_points_to(l);
                let self1 = *l;
                close VecDeque_raw(t, self1, alloc_id, ptr, cap, head, len);
                close RingBuf::<T>(alloc_id.lft, t, ptr, cap, head, len);
                close <VecDeque<T, A>>.own(t, self1);
                close_points_to(&(*l).buf);
                close VecDeque_full_borrow_content::<T, A>(t, l)();
            } {
                close_full_borrow_strong_m(klong, VecDeque_full_borrow_content::<T, A>(t, l), sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head)))));
                full_borrow_mono(klong, k, sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head)))));
            }
        }
        full_borrow_split_m(k, raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head))));
        full_borrow_split_m(k, VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head)));
        full_borrow_split_m(k, array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, head + len - cap), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, cap - head));
        raw_vec::close_RawVec_full_borrow(k, t, &(*l).buf, alloc_id, ptr, cap);
        raw_vec::RawVec_share_full_(k, &(*l).buf);
        full_borrow_into_frac_m(k, VecDeque_frac_borrow_content(l, head, len));
        close VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
        leak VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
        lifetime_inclusion_trans(k, lft_of_type::<A>(), alloc_id.lft);
        array_at_lft_share_full(k, alloc_id.lft, t, ptr, head + len - cap);
        array_at_lft_share_full(k, alloc_id.lft, t, ptr + head, cap - head);
        close RingBuf_share::<T>(k, t, ptr, cap, head, len);
        leak RingBuf_share::<T>(k, t, ptr, cap, head, len);
    }
    close <VecDeque<T, A>>.share(k, t, l);
    leak <VecDeque<T, A>>.share(k, t, l);
}

lem VecDeque_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *VecDeque<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]VecDeque_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]VecDeque_share::<T, A>(k1, t, l);
{
    open VecDeque_share::<T, A>(k, t, l);
    assert [_]VecDeque_share_(k, t, l, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    VecDeque_share__mono::<T, A>(k, k1, l);
    open RingBuf_share::<T>(k, t, ptr, cap, head, len);
    if head + len <= cap {
        array_share_mono(k, k1, ptr + head);
    } else {
        array_share_mono(k, k1, ptr);
        array_share_mono(k, k1, ptr + head);
    }
    close RingBuf_share::<T>(k1, t, ptr, cap, head, len);
    leak RingBuf_share::<T>(k1, t, ptr, cap, head, len);
    close VecDeque_share::<T, A>(k1, t, l);
    leak VecDeque_share::<T, A>(k1, t, l);
}

lem init_ref_VecDeque<T, A>(p: *VecDeque<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]VecDeque_share::<T, A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]VecDeque_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open <VecDeque<T, A>>.share(k, t, x);
    init_ref_VecDeque_m(p);
    close <VecDeque<T, A>>.share(k, t, p);
    leak <VecDeque<T, A>>.share(k, t, p);
}

lem VecDeque_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Sync(typeid(VecDeque<T, A>)) == true &*& [_]VecDeque_share::<T, A>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]VecDeque_share::<T, A>(k, t1, l);
{
    open <VecDeque<T, A>>.share(k, t0, l);
    assert [_]VecDeque_share_(k, t0, l, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    VecDeque_sync_(t1);
    open RingBuf_share::<T>(k, t0, ptr, cap, head, len);
    if head + len <= cap {
        array_sync(t1, ptr + head);
    } else {
        array_sync(t1, ptr);
        array_sync(t1, ptr + head);
    }
    close RingBuf_share::<T>(k, t1, ptr, cap, head, len);
    leak RingBuf_share::<T>(k, t1, ptr, cap, head, len);
    close <VecDeque<T, A>>.share(k, t1, l);
    leak <VecDeque<T, A>>.share(k, t1, l);
}

fix wrap_idx(i: usize, cap: usize) -> usize {
    if i >= cap { i - cap } else { i }
}

fix wrapping_add_usize(a: usize, b: usize) -> usize {
    if a + b <= usize::MAX { a + b } else { a + b - usize::MAX - 1 }
}

lem mul_add_l(a: i32, b: i32, c: i32)
    req true;
    ens (a + b) * c == a * c + b * c;
{
    if 0 <= b {
        let n = 0;
        while n < b
            inv 0 <= n &*& n <= b &*& (a + n) * c == a * c + n * c;
            decreases b - n;
        {
            n = n + 1;
        }
    } else {
        let n = 0;
        while n > b
            inv b <= n &*& n <= 0 &*& (a + n) * c == a * c + n * c;
            decreases n - b;
        {
            n = n - 1;
        }
    }
}

lem ptr_add_assoc<T>(p: *T, a: i32, b: i32)
    req true;
    ens (p + a) + b == p + (a + b);
{
    mul_add_l(a, b, std::mem::size_of::<T>());
}

lem array_at_lft_snoc<T>(k: lifetime_t, p: *T, n: usize)
    req array_at_lft::<T>(k, p, n, ?elems) &*& points_to_at_lft::<T>(k, p + n, ?x) &*& pointer_within_limits(p + n + 1) == true;
    ens array_at_lft::<T>(k, p, n + 1, append(elems, [x]));
{
    open array_at_lft::<T>(k, p, n, elems);
    if n == 0 {
        close array_at_lft::<T>(k, p + 1, 0, []);
        close array_at_lft::<T>(k, p, 1, [x]);
    } else {
        array_at_lft_snoc::<T>(k, p + 1, n - 1);
        close array_at_lft::<T>(k, p, n + 1, _);
    }
}

lem array_at_lft__pop_last<T>(k: lifetime_t, p: *T, n: usize)
    req array_at_lft_::<T>(k, p, n, ?vs) &*& 1 <= n;
    ens array_at_lft_::<T>(k, p, n - 1, _) &*& points_to_at_lft_::<T>(k, p + (n - 1), _);
{
    array_at_lft__split(p, n - 1);
    open array_at_lft_::<T>(k, p + (n - 1), 1, _);
    open array_at_lft_::<T>(k, p + n, 0, _);
}

pred RingBuf_back_hole<T>(lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize, idx: usize) =
    0 <= len &*& len < cap &*& 0 <= head &*& head < cap &*& 0 <= idx &*& idx < cap &*&
    pointer_within_limits(ptr) == true &*& pointer_within_limits(ptr + cap) == true &*&
    if std::mem::size_of::<T>() == 0 {
        RingBuf::<T>(lft, t, ptr, cap, head, len)
    } else {
        idx == wrap_idx(head + len, cap) &*&
        if head + len < cap {
            array_at_lft_(lft, ptr, head, _) &*&
            array_at_lft(lft, ptr + head, len, ?vs) &*& foreach(vs, own::<T>(t)) &*&
            array_at_lft_(lft, ptr + head + len + 1, cap - head - len - 1, _)
        } else if head + len == cap {
            array_at_lft_(lft, ptr + 1, head - 1, _) &*&
            array_at_lft(lft, ptr + head, cap - head, ?front) &*& foreach(front, own::<T>(t))
        } else {
            array_at_lft(lft, ptr, head + len - cap, ?back) &*& foreach(back, own::<T>(t)) &*&
            array_at_lft_(lft, ptr + (head + len - cap) + 1, cap - len - 1, _) &*&
            array_at_lft(lft, ptr + head, cap - head, ?front) &*& foreach(front, own::<T>(t))
        }
    };

lem RingBuf_extract_back_slot<T>(lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize, idx: usize)
    req RingBuf::<T>(lft, t, ptr, cap, head, len) &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        len < cap &*& 0 <= idx &*& idx < cap &*&
        (std::mem::size_of::<T>() == 0 || idx == wrap_idx(head + len, cap));
    ens RingBuf_back_hole::<T>(lft, t, ptr, cap, head, len, idx) &*&
        points_to_at_lft_::<T>(lft, ptr + idx, _);
{
    if std::mem::size_of::<T>() == 0 {
        open RingBuf::<T>(lft, t, ptr, cap, head, len);
        close RingBuf::<T>(lft, t, ptr, cap, head, len);
        close array_at_lft_::<u8>(lft, (ptr + idx) as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_::<T>(ptr + idx, 1);
        open array_at_lft_::<T>(lft, ptr + idx, 1, _);
        open array_at_lft_::<T>(lft, ptr + idx + 1, 0, _);
        close RingBuf_back_hole::<T>(lft, t, ptr, cap, head, len, idx);
    } else {
        open RingBuf::<T>(lft, t, ptr, cap, head, len);
        if head + len < cap {
            ptr_add_assoc::<T>(ptr, head + len, cap - head - len);
            open array_at_lft_::<T>(lft, ptr + head + len, cap - head - len, _);
            close RingBuf_back_hole::<T>(lft, t, ptr, cap, head, len, idx);
        } else if head + len == cap {
            ptr_add_assoc::<T>(ptr, head, cap - head);
            open array_at_lft_::<T>(lft, ptr + cap, 0, _);
            open array_at_lft_::<T>(lft, ptr, head, _);
            close RingBuf_back_hole::<T>(lft, t, ptr, cap, head, len, idx);
        } else {
            ptr_add_assoc::<T>(ptr, head, cap - head);
            open array_at_lft_::<T>(lft, ptr + (head + len - cap), cap - len, _);
            close RingBuf_back_hole::<T>(lft, t, ptr, cap, head, len, idx);
        }
    }
}

lem RingBuf_insert_back_slot<T>(lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize, idx: usize, elem: T)
    req RingBuf_back_hole::<T>(lft, t, ptr, cap, head, len, idx) &*&
        points_to_at_lft::<T>(lft, ptr + idx, elem) &*& <T>.own(t, elem);
    ens RingBuf::<T>(lft, t, ptr, cap, head, len + 1);
{
    open RingBuf_back_hole::<T>(lft, t, ptr, cap, head, len, idx);
    if std::mem::size_of::<T>() == 0 {
        open RingBuf::<T>(lft, t, ptr, cap, head, len);
        if head + len < cap {
            array_at_lft_snoc::<T>(lft, ptr + head, len);
            assert foreach(?vs, own::<T>(t));
            close own::<T>(t)(elem);
            close foreach([], own::<T>(t));
            close foreach([elem], own::<T>(t));
            foreach_append(vs, [elem]);
            open array_at_lft_::<T>(lft, ptr + head + len, cap - head - len, _);
            leak points_to_at_lft_::<T>(lft, ptr + head + len, _);
            close RingBuf::<T>(lft, t, ptr, cap, head, len + 1);
        } else if head + len == cap {
            close array_at_lft::<T>(lft, ptr + 1, 0, []);
            close array_at_lft::<T>(lft, ptr, 1, [elem]);
            close own::<T>(t)(elem);
            close foreach([], own::<T>(t));
            close foreach([elem], own::<T>(t));
            open array_at_lft_::<T>(lft, ptr, head, _);
            leak points_to_at_lft_::<T>(lft, ptr, _);
            open array_at_lft_::<T>(lft, ptr + cap, 0, _);
            close RingBuf::<T>(lft, t, ptr, cap, head, len + 1);
        } else {
            assert array_at_lft(lft, ptr, head + len - cap, ?back);
            array_at_lft_snoc::<T>(lft, ptr, head + len - cap);
            close own::<T>(t)(elem);
            close foreach([], own::<T>(t));
            close foreach([elem], own::<T>(t));
            foreach_append(back, [elem]);
            open array_at_lft_::<T>(lft, ptr + (head + len - cap), cap - len, _);
            leak points_to_at_lft_::<T>(lft, ptr + (head + len - cap), _);
            close RingBuf::<T>(lft, t, ptr, cap, head, len + 1);
        }
    } else {
        if head + len < cap {
            assert idx == head + len;
            ptr_add_assoc::<T>(ptr, head, len);
            assert array_at_lft(lft, ptr + head, len, ?vs);
            array_at_lft_snoc::<T>(lft, ptr + head, len);
            close own::<T>(t)(elem);
            close foreach([], own::<T>(t));
            close foreach([elem], own::<T>(t));
            foreach_append(vs, [elem]);
            ptr_add_assoc::<T>(ptr + head, len, 1);
            close RingBuf::<T>(lft, t, ptr, cap, head, len + 1);
        } else if head + len == cap {
            close array_at_lft::<T>(lft, ptr + 1, 0, []);
            close array_at_lft::<T>(lft, ptr, 1, [elem]);
            close own::<T>(t)(elem);
            close foreach([], own::<T>(t));
            close foreach([elem], own::<T>(t));
            close RingBuf::<T>(lft, t, ptr, cap, head, len + 1);
        } else {
            assert array_at_lft(lft, ptr, head + len - cap, ?back);
            array_at_lft_snoc::<T>(lft, ptr, head + len - cap);
            close own::<T>(t)(elem);
            close foreach([], own::<T>(t));
            close foreach([elem], own::<T>(t));
            foreach_append(back, [elem]);
            ptr_add_assoc::<T>(ptr, head + len - cap, 1);
            close RingBuf::<T>(lft, t, ptr, cap, head, len + 1);
        }
    }
}

pred RingBuf_front_hole<T>(lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, old_head: usize, new_head: usize, len: usize) =
    0 <= len &*& len < cap &*& 0 <= old_head &*& old_head < cap &*& 0 <= new_head &*& new_head < cap &*&
    pointer_within_limits(ptr) == true &*& pointer_within_limits(ptr + cap) == true &*&
    if std::mem::size_of::<T>() == 0 {
        RingBuf::<T>(lft, t, ptr, cap, old_head, len)
    } else {
        new_head == (if old_head == 0 { cap - 1 } else { old_head - 1 }) &*&
        if old_head == 0 {
            array_at_lft(lft, ptr, len, ?vs) &*& foreach(vs, own::<T>(t)) &*&
            array_at_lft_(lft, ptr + len, cap - len - 1, _)
        } else if old_head + len <= cap {
            array_at_lft_(lft, ptr, old_head - 1, _) &*&
            array_at_lft(lft, ptr + old_head, len, ?vs) &*& foreach(vs, own::<T>(t)) &*&
            array_at_lft_(lft, ptr + old_head + len, cap - old_head - len, _)
        } else {
            array_at_lft(lft, ptr, old_head + len - cap, ?back) &*& foreach(back, own::<T>(t)) &*&
            array_at_lft_(lft, ptr + (old_head + len - cap), cap - len - 1, _) &*&
            array_at_lft(lft, ptr + old_head, cap - old_head, ?front) &*& foreach(front, own::<T>(t))
        }
    };

lem RingBuf_extract_front_slot<T>(lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, old_head: usize, new_head: usize, len: usize)
    req RingBuf::<T>(lft, t, ptr, cap, old_head, len) &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        len < cap &*& 0 <= new_head &*& new_head < cap &*&
        (std::mem::size_of::<T>() == 0 || new_head == (if old_head == 0 { cap - 1 } else { old_head - 1 }));
    ens RingBuf_front_hole::<T>(lft, t, ptr, cap, old_head, new_head, len) &*&
        points_to_at_lft_::<T>(lft, ptr + new_head, _);
{
    if std::mem::size_of::<T>() == 0 {
        open RingBuf::<T>(lft, t, ptr, cap, old_head, len);
        close RingBuf::<T>(lft, t, ptr, cap, old_head, len);
        close array_at_lft_::<u8>(lft, (ptr + new_head) as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_::<T>(ptr + new_head, 1);
        open array_at_lft_::<T>(lft, ptr + new_head, 1, _);
        open array_at_lft_::<T>(lft, ptr + new_head + 1, 0, _);
        close RingBuf_front_hole::<T>(lft, t, ptr, cap, old_head, new_head, len);
    } else {
        open RingBuf::<T>(lft, t, ptr, cap, old_head, len);
        if old_head == 0 {
            ptr_add_assoc::<T>(ptr, len, cap - len);
            open array_at_lft_::<T>(lft, ptr, 0, _);
            array_at_lft__pop_last::<T>(lft, ptr + len, cap - len);
            ptr_add_assoc::<T>(ptr, len, cap - len - 1);
            close RingBuf_front_hole::<T>(lft, t, ptr, cap, old_head, new_head, len);
        } else if old_head + len <= cap {
            ptr_add_assoc::<T>(ptr, old_head + len, cap - old_head - len);
            array_at_lft__pop_last::<T>(lft, ptr, old_head);
            close RingBuf_front_hole::<T>(lft, t, ptr, cap, old_head, new_head, len);
        } else {
            ptr_add_assoc::<T>(ptr, old_head, cap - old_head);
            array_at_lft__pop_last::<T>(lft, ptr + (old_head + len - cap), cap - len);
            ptr_add_assoc::<T>(ptr, old_head + len - cap, cap - len - 1);
            close RingBuf_front_hole::<T>(lft, t, ptr, cap, old_head, new_head, len);
        }
    }
}

lem ZST_RingBuf_rehead<T>(lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, old_head: usize, new_head: usize, len: usize)
    req std::mem::size_of::<T>() == 0 &*& ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        RingBuf::<T>(lft, t, ptr, cap, old_head, len) &*&
        (if cap == 0 { new_head == 0 } else { 0 <= new_head &*& new_head < cap });
    ens RingBuf::<T>(lft, t, ptr, cap, new_head, len);
{
    open RingBuf::<T>(lft, t, ptr, cap, old_head, len);
    if old_head + len <= cap {
        leak array_at_lft_::<T>(lft, ptr, old_head, _);
        leak array_at_lft_::<T>(lft, ptr + old_head + len, cap - old_head - len, _);
    } else {
        leak array_at_lft_::<T>(lft, ptr + (old_head + len - cap), cap - len, _);
        assert array_at_lft(lft, ptr, old_head + len - cap, ?back);
        assert array_at_lft(lft, ptr + old_head, cap - old_head, ?front);
        array_at_lft_join(ptr);
        foreach_append(front, back);
    }
    assert array_at_lft(lft, ptr, len, ?all_vs);
    assert foreach(all_vs, own::<T>(t));
    if new_head + len <= cap {
        close array_at_lft_::<u8>(lft, ptr as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_::<T>(ptr, new_head);
        close array_at_lft_::<u8>(lft, ptr as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_::<T>(ptr + new_head + len, cap - new_head - len);
        close RingBuf::<T>(lft, t, ptr, cap, new_head, len);
    } else {
        array_at_lft_split(ptr, new_head + len - cap);
        foreach_split(all_vs, own::<T>(t), new_head + len - cap);
        close array_at_lft_::<u8>(lft, ptr as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_::<T>(ptr + (new_head + len - cap), cap - len);
        close RingBuf::<T>(lft, t, ptr, cap, new_head, len);
    }
}

lem RingBuf_insert_front_slot<T>(lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, old_head: usize, new_head: usize, len: usize, elem: T)
    req RingBuf_front_hole::<T>(lft, t, ptr, cap, old_head, new_head, len) &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        points_to_at_lft::<T>(lft, ptr + new_head, elem) &*& <T>.own(t, elem);
    ens RingBuf::<T>(lft, t, ptr, cap, new_head, len + 1);
{
    open RingBuf_front_hole::<T>(lft, t, ptr, cap, old_head, new_head, len);
    if std::mem::size_of::<T>() == 0 {
        ZST_RingBuf_rehead::<T>(lft, t, ptr, cap, old_head, 0, len);
        open RingBuf::<T>(lft, t, ptr, cap, 0, len);
        leak array_at_lft_::<T>(lft, ptr, 0, _);
        leak array_at_lft_::<T>(lft, ptr + len, cap - len, _);
        assert array_at_lft(lft, ptr, len, ?vs);
        close array_at_lft::<T>(lft, ptr, len + 1, cons(elem, vs));
        close own::<T>(t)(elem);
        close foreach(cons(elem, vs), own::<T>(t));
        close array_at_lft_::<u8>(lft, ptr as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_::<T>(ptr, 0);
        close array_at_lft_::<u8>(lft, ptr as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_::<T>(ptr + (len + 1), cap - (len + 1));
        close RingBuf::<T>(lft, t, ptr, cap, 0, len + 1);
        ZST_RingBuf_rehead::<T>(lft, t, ptr, cap, 0, new_head, len + 1);
    } else if old_head == 0 {
        ptr_add_assoc::<T>(ptr, len, cap - len - 1);
        ptr_add_assoc::<T>(ptr, cap - 1, 1);
        if len == 0 {
            open array_at_lft::<T>(lft, ptr, 0, _);
            open foreach([], own::<T>(t));
            close array_at_lft::<T>(lft, ptr + cap, 0, []);
            close array_at_lft::<T>(lft, ptr + (cap - 1), 1, [elem]);
            close own::<T>(t)(elem);
            close foreach([], own::<T>(t));
            close foreach([elem], own::<T>(t));
            close array_at_lft_::<T>(lft, ptr + cap, 0, []);
            close RingBuf::<T>(lft, t, ptr, cap, cap - 1, 1);
        } else {
            close array_at_lft::<T>(lft, ptr + cap, 0, []);
            close array_at_lft::<T>(lft, ptr + (cap - 1), 1, [elem]);
            close own::<T>(t)(elem);
            close foreach([], own::<T>(t));
            close foreach([elem], own::<T>(t));
            close RingBuf::<T>(lft, t, ptr, cap, cap - 1, len + 1);
        }
    } else if old_head + len <= cap {
        assert array_at_lft(lft, ptr + old_head, len, ?vs);
        ptr_add_assoc::<T>(ptr, old_head - 1, 1);
        close array_at_lft::<T>(lft, ptr + (old_head - 1), len + 1, cons(elem, vs));
        close own::<T>(t)(elem);
        close foreach(cons(elem, vs), own::<T>(t));
        ptr_add_assoc::<T>(ptr, old_head - 1, len + 1);
        ptr_add_assoc::<T>(ptr, old_head, len);
        close RingBuf::<T>(lft, t, ptr, cap, old_head - 1, len + 1);
    } else {
        assert array_at_lft(lft, ptr + old_head, cap - old_head, ?front);
        ptr_add_assoc::<T>(ptr, old_head + len - cap, cap - len - 1);
        ptr_add_assoc::<T>(ptr, old_head - 1, 1);
        close array_at_lft::<T>(lft, ptr + (old_head - 1), cap - (old_head - 1), cons(elem, front));
        close own::<T>(t)(elem);
        close foreach(cons(elem, front), own::<T>(t));
        close RingBuf::<T>(lft, t, ptr, cap, old_head - 1, len + 1);
    }
}

lem mul_comm(a: i32, b: i32)
    req true;
    ens a * b == b * a;
{
    if 0 <= b {
        let n = 0;
        while n < b
            inv 0 <= n &*& n <= b &*& a * n == n * a;
            decreases b - n;
        {
            mul_add_l(n, 1, a);
            n = n + 1;
        }
    } else {
        let n = 0;
        while n > b
            inv b <= n &*& n <= 0 &*& a * n == n * a;
            decreases n - b;
        {
            mul_add_l(n, -1, a);
            n = n - 1;
        }
    }
}

lem mul_assoc(a: i32, b: i32, c: i32)
    req true;
    ens (a * b) * c == a * (b * c);
{
    if 0 <= a {
        let n = 0;
        while n < a
            inv 0 <= n &*& n <= a &*& (n * b) * c == n * (b * c);
            decreases a - n;
        {
            mul_add_l(n * b, b, c);
            n = n + 1;
        }
    } else {
        let n = 0;
        while n > a
            inv a <= n &*& n <= 0 &*& (n * b) * c == n * (b * c);
            decreases n - a;
        {
            mul_add_l(n * b, -b, c);
            n = n - 1;
        }
    }
}

lem ptr_add_aligned<T>(p: *T, off: i32)
    req p as usize % std::mem::align_of::<T>() == 0 &*& pointer_within_limits(p) == true &*& 0 <= off;
    ens (p + off) as usize % std::mem::align_of::<T>() == 0;
{
    ptr_provenance_min_addr_limits((p as pointer).provenance);
    size_align::<T>();
    std::alloc::Layout_inv(Layout::new::<T>());
    let al = std::mem::align_of::<T>();
    let sz = std::mem::size_of::<T>();
    mul_mono_l(0, off, sz);
    div_rem_nonneg(p as usize, al);
    div_rem_nonneg(sz, al);
    let q_p = (p as usize) / al;
    let q_sz = sz / al;
    mul_assoc(off, q_sz, al);
    mul_add_l(q_p, off * q_sz, al);
    mul_comm(q_p + off * q_sz, al);
    div_rem_nonneg_unique((p + off) as usize, al, q_p + off * q_sz, 0);
}

lem ZST_array_at_lft__unique<T>(k: lifetime_t, p: *T, n: usize)
    req std::mem::size_of::<T>() == 0 &*& array_at_lft_::<T>(k, p, n, ?vs);
    ens array_at_lft_::<T>(k, p, n, vs) &*& vs == vals__of_u8s_::<T>([], n);
{
    array_at_lft__to_u8s_at_lft_::<T>(p, n);
    assert array_at_lft_::<u8>(k, p as *u8, 0, ?bs);
    open array_at_lft_::<u8>(k, p as *u8, 0, bs);
    close array_at_lft_::<u8>(k, p as *u8, 0, []);
    u8s_at_lft__to_array_at_lft_::<T>(p, n);
}

pred ParkedArray<T>(f: real, p: *T, n: usize, vs: list<T>) = [f]p[..n] |-> vs;
pred ParkedArrayAtLft<T>(k: lifetime_t, p: *T, n: usize, vs: list<T>) = array_at_lft::<T>(k, p, n, vs);
pred ParkedArrayAtLft_<T>(k: lifetime_t, p: *T, n: usize;) =
    pointer_within_limits(p) == true &*& array_at_lft_::<T>(k, p, n, _);

lem ParkedArrayAtLft__limits<T>(k: lifetime_t, p: *T, n: usize)
    req ParkedArrayAtLft_::<T>(k, p, n);
    ens ParkedArrayAtLft_::<T>(k, p, n) &*& pointer_within_limits(p) == true;
{
    open ParkedArrayAtLft_::<T>(k, p, n);
    close ParkedArrayAtLft_::<T>(k, p, n);
}

lem array_at_lft_join_exact<T>(k: lifetime_t, p: *T, n1: usize, vs1: list<T>, n2: usize, vs2: list<T>)
    req array_at_lft::<T>(k, p, n1, vs1) &*& array_at_lft::<T>(k, p + n1, n2, vs2);
    ens array_at_lft::<T>(k, p, n1 + n2, append(vs1, vs2));
{
    if n1 == 0 {
        open array_at_lft::<T>(k, p, 0, vs1);
    } else {
        open array_at_lft::<T>(k, p, n1, vs1);
        assert vs1 == cons(?v, ?vs1t);
        ptr_add_assoc::<T>(p, 1, n1 - 1);
        array_at_lft_join_exact::<T>(k, p + 1, n1 - 1, vs1t, n2, vs2);
        close array_at_lft::<T>(k, p, n1 + n2, cons(v, append(vs1t, vs2)));
    }
}

pred CopySrcDst_<T>(k: lifetime_t, ptr: *T, src: usize, dst: usize, len: usize; vs: list<option<T>>) =
    if src == dst {
        array_at_lft_::<T>(k, ptr + src, len, vs)
    } else if src + len <= dst || dst + len <= src {
        array_at_lft_::<T>(k, ptr + src, len, vs) &*&
        ParkedArrayAtLft_::<T>(k, ptr + dst, len)
    } else if src < dst {
        array_at_lft_::<T>(k, ptr + src, len, vs) &*&
        ParkedArrayAtLft_::<T>(k, ptr + src + len, dst - src)
    } else {
        ParkedArrayAtLft_::<T>(k, ptr + dst, src - dst) &*&
        array_at_lft_::<T>(k, ptr + src, len, vs)
    };

pred CopyResult_<T>(k: lifetime_t, ptr: *T, src: usize, dst: usize, len: usize, vs: list<option<T>>) =
    if src == dst {
        array_at_lft_::<T>(k, ptr + dst, len, vs)
    } else if src + len <= dst || dst + len <= src {
        array_at_lft_::<T>(k, ptr + dst, len, vs) &*&
        ParkedArrayAtLft_::<T>(k, ptr + src, len)
    } else if src < dst {
        ParkedArrayAtLft_::<T>(k, ptr + src, dst - src) &*&
        array_at_lft_::<T>(k, ptr + dst, len, vs)
    } else {
        array_at_lft_::<T>(k, ptr + dst, len, vs) &*&
        ParkedArrayAtLft_::<T>(k, ptr + dst + len, src - dst)
    };

lem my_append_assoc<T>(xs: list<T>, ys: list<T>, zs: list<T>)
    req true;
    ens append(append(xs, ys), zs) == append(xs, append(ys, zs));
{
    match xs {
        nil => {}
        cons(x, xs0) => { my_append_assoc(xs0, ys, zs); }
    }
}

lem my_map_append<A, B>(f: fix(A, B), xs: list<A>, ys: list<A>)
    req true;
    ens map(f, append(xs, ys)) == append(map(f, xs), map(f, ys));
{
    match xs {
        nil => {}
        cons(x, xs0) => { my_map_append(f, xs0, ys); }
    }
}

lem my_map_take_drop<A, B>(f: fix(A, B), n: i32, xs: list<A>)
    req 0 <= n &*& n <= length(xs);
    ens take(n, map(f, xs)) == map(f, take(n, xs)) &*& drop(n, map(f, xs)) == map(f, drop(n, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if n > 0 { my_map_take_drop(f, n - 1, xs0); }
        }
    }
}

lem my_length_map<A, B>(f: fix(A, B), xs: list<A>)
    req true;
    ens length(map(f, xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { my_length_map(f, xs0); }
    }
}

lem my_take_append_le<T>(n: i32, xs: list<T>, ys: list<T>)
    req 0 <= n &*& n <= length(xs);
    ens take(n, append(xs, ys)) == take(n, xs) &*& drop(n, append(xs, ys)) == append(drop(n, xs), ys);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if n > 0 { my_take_append_le(n - 1, xs0, ys); }
        }
    }
}

lem my_take_append_ge<T>(n: i32, xs: list<T>, ys: list<T>)
    req length(xs) <= n &*& n <= length(xs) + length(ys);
    ens take(n, append(xs, ys)) == append(xs, take(n - length(xs), ys)) &*& drop(n, append(xs, ys)) == drop(n - length(xs), ys);
{
    match xs {
        nil => {}
        cons(x, xs0) => { my_take_append_ge(n - 1, xs0, ys); }
    }
}

lem ParkedArrayAtLft__split<T>(k: lifetime_t, p: *T, n: usize, m: usize)
    req ParkedArrayAtLft_::<T>(k, p, n) &*& 0 <= m &*& m <= n;
    ens ParkedArrayAtLft_::<T>(k, p, m) &*& ParkedArrayAtLft_::<T>(k, p + m, n - m);
{
    open ParkedArrayAtLft_::<T>(k, p, n);
    array_at_lft__split::<T>(p, m);
    close ParkedArrayAtLft_::<T>(k, p, m);
    close ParkedArrayAtLft_::<T>(k, p + m, n - m);
}

lem ParkedArrayAtLft__join<T>(k: lifetime_t, p: *T, n1: usize, n2: usize)
    req ParkedArrayAtLft_::<T>(k, p, n1) &*& ParkedArrayAtLft_::<T>(k, p + n1, n2);
    ens ParkedArrayAtLft_::<T>(k, p, n1 + n2);
{
    open ParkedArrayAtLft_::<T>(k, p, n1);
    open ParkedArrayAtLft_::<T>(k, p + n1, n2);
    array_at_lft__join::<T>(p);
    close ParkedArrayAtLft_::<T>(k, p, n1 + n2);
}

lem ParkedArrayAtLft__drop_empty<T>(k: lifetime_t, p: *T)
    req ParkedArrayAtLft_::<T>(k, p, 0);
    ens true;
{
    open ParkedArrayAtLft_::<T>(k, p, 0);
    open array_at_lft_::<T>(k, p, 0, _);
}

pred CopyAdjRight_<T>(k: lifetime_t, ptr: *T, src: usize, dst: usize, len: usize;) =
    if src + len <= dst {
        ParkedArrayAtLft_::<T>(k, ptr + src + len, dst - (src + len))
    } else {
        true
    };

lem prep_copy_right<T>(k: lifetime_t, ptr: *T, src: usize, dst: usize, len: usize)
    req 0 <= src &*& src < dst &*& 0 <= len &*&
        array_at_lft_::<T>(k, ptr + src, len, ?vs) &*&
        ParkedArrayAtLft_::<T>(k, ptr + src + len, dst - src);
    ens CopySrcDst_::<T>(k, ptr, src, dst, len, vs) &*&
        CopyAdjRight_::<T>(k, ptr, src, dst, len);
{
    if src + len <= dst {
        ParkedArrayAtLft__split::<T>(k, ptr + src + len, dst - src, dst - (src + len));
        ptr_add_assoc::<T>(ptr, src + len, dst - (src + len));
    }
    ptr_add_assoc::<T>(ptr, src, len);
    close CopySrcDst_::<T>(k, ptr, src, dst, len, vs);
    close CopyAdjRight_::<T>(k, ptr, src, dst, len);
}

lem finish_copy_right<T>(k: lifetime_t, ptr: *T, src: usize, dst: usize, len: usize, vs: list<option<T>>)
    req 0 <= src &*& src < dst &*& 0 <= len &*&
        CopyResult_::<T>(k, ptr, src, dst, len, vs) &*&
        CopyAdjRight_::<T>(k, ptr, src, dst, len);
    ens array_at_lft_::<T>(k, ptr + dst, len, vs) &*&
        ParkedArrayAtLft_::<T>(k, ptr + src, dst - src);
{
    open CopyResult_::<T>(k, ptr, src, dst, len, vs);
    open CopyAdjRight_::<T>(k, ptr, src, dst, len);
    if src + len <= dst {
        ptr_add_assoc::<T>(ptr, src, len);
        ParkedArrayAtLft__join::<T>(k, ptr + src, len, dst - (src + len));
    }
}

pred CopyAdjLeft_<T>(k: lifetime_t, ptr: *T, src: usize, dst: usize, len: usize;) =
    if dst + len <= src {
        ParkedArrayAtLft_::<T>(k, ptr + dst + len, src - (dst + len))
    } else {
        true
    };

lem prep_copy_left<T>(k: lifetime_t, ptr: *T, src: usize, dst: usize, len: usize)
    req 0 <= dst &*& dst < src &*& 0 <= len &*&
        ParkedArrayAtLft_::<T>(k, ptr + dst, src - dst) &*&
        array_at_lft_::<T>(k, ptr + src, len, ?vs);
    ens CopySrcDst_::<T>(k, ptr, src, dst, len, vs) &*&
        CopyAdjLeft_::<T>(k, ptr, src, dst, len);
{
    if dst + len <= src {
        ParkedArrayAtLft__split::<T>(k, ptr + dst, src - dst, len);
        ptr_add_assoc::<T>(ptr, dst, len);
    }
    close CopySrcDst_::<T>(k, ptr, src, dst, len, vs);
    close CopyAdjLeft_::<T>(k, ptr, src, dst, len);
}

lem finish_copy_left<T>(k: lifetime_t, ptr: *T, src: usize, dst: usize, len: usize, vs: list<option<T>>)
    req 0 <= dst &*& dst < src &*& 0 <= len &*&
        CopyResult_::<T>(k, ptr, src, dst, len, vs) &*&
        CopyAdjLeft_::<T>(k, ptr, src, dst, len);
    ens array_at_lft_::<T>(k, ptr + dst, len, vs) &*&
        ParkedArrayAtLft_::<T>(k, ptr + dst + len, src - dst);
{
    open CopyResult_::<T>(k, ptr, src, dst, len, vs);
    open CopyAdjLeft_::<T>(k, ptr, src, dst, len);
    if dst + len <= src {
        ptr_add_assoc::<T>(ptr, dst + len, src - (dst + len));
        ParkedArrayAtLft__join::<T>(k, ptr + dst + len, src - (dst + len), len);
    } else {
        ptr_add_assoc::<T>(ptr, dst, len);
    }
}

fix wrap_idx_fix(i: usize, cap: usize) -> usize {
    if i >= cap { i - cap } else { i }
}

fix wrap_sub_fix(dst: usize, src: usize, cap: usize) -> usize {
    if dst >= src { dst - src } else { cap - (src - dst) }
}

pred RingArc_<T>(k: lifetime_t, ptr: *T, cap: usize, start: usize, n: usize; vs: list<option<T>>) =
    0 <= start &*& (if cap == 0 { start == 0 } else { start < cap }) &*& 0 <= n &*& n <= cap &*&
    if start + n <= cap {
        array_at_lft_::<T>(k, ptr + start, n, vs)
    } else {
        array_at_lft_::<T>(k, ptr + start, cap - start, ?front) &*&
        array_at_lft_::<T>(k, ptr, start + n - cap, ?back) &*&
        vs == append(front, back)
    };

pred ParkedRingArc_<T>(k: lifetime_t, ptr: *T, cap: usize, start: usize, n: usize;) =
    0 <= start &*& (if cap == 0 { start == 0 } else { start < cap }) &*& 0 <= n &*& n <= cap &*&
    if start + n <= cap {
        ParkedArrayAtLft_::<T>(k, ptr + start, n)
    } else {
        ParkedArrayAtLft_::<T>(k, ptr + start, cap - start) &*&
        ParkedArrayAtLft_::<T>(k, ptr, start + n - cap)
    };

lem RingArc__mk_empty_parked<T>(k: lifetime_t, ptr: *T, cap: usize, start: usize, n: usize)
    req 0 < cap &*& 0 < n &*& RingArc_::<T>(k, ptr, cap, start, n, ?vs);
    ens RingArc_::<T>(k, ptr, cap, start, n, vs) &*& ParkedRingArc_::<T>(k, ptr, cap, start, 0);
{
    open RingArc_::<T>(k, ptr, cap, start, n, vs);
    close array_at_lft_::<T>(k, ptr + start, 0, []);
    close ParkedArrayAtLft_::<T>(k, ptr + start, 0);
    close ParkedRingArc_::<T>(k, ptr, cap, start, 0);
    close RingArc_::<T>(k, ptr, cap, start, n, vs);
}

pred WrapCopySrcDst_<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize; vs: list<option<T>>) =
    0 <= src &*& 0 <= dst &*& 0 <= len &*& len <= cap &*&
    (if cap == 0 { src == 0 &*& dst == 0 } else { src < cap &*& dst < cap }) &*&
    if src == dst || len == 0 {
        RingArc_::<T>(k, ptr, cap, src, len, vs)
    } else if wrap_sub_fix(dst, src, cap) >= len && cap - wrap_sub_fix(dst, src, cap) >= len {
        RingArc_::<T>(k, ptr, cap, src, len, vs) &*&
        ParkedRingArc_::<T>(k, ptr, cap, dst, len)
    } else if wrap_sub_fix(dst, src, cap) < len {
        RingArc_::<T>(k, ptr, cap, src, len, vs) &*&
        ParkedRingArc_::<T>(k, ptr, cap, wrap_idx_fix(src + len, cap), wrap_sub_fix(dst, src, cap))
    } else {
        ParkedRingArc_::<T>(k, ptr, cap, dst, cap - wrap_sub_fix(dst, src, cap)) &*&
        RingArc_::<T>(k, ptr, cap, src, len, vs)
    };

pred WrapCopyResult_<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>) =
    0 <= src &*& 0 <= dst &*& 0 <= len &*& len <= cap &*&
    (if cap == 0 { src == 0 &*& dst == 0 } else { src < cap &*& dst < cap }) &*&
    if src == dst || len == 0 {
        RingArc_::<T>(k, ptr, cap, src, len, vs)
    } else if wrap_sub_fix(dst, src, cap) >= len && cap - wrap_sub_fix(dst, src, cap) >= len {
        RingArc_::<T>(k, ptr, cap, dst, len, vs) &*&
        ParkedRingArc_::<T>(k, ptr, cap, src, len)
    } else if wrap_sub_fix(dst, src, cap) < len {
        ParkedRingArc_::<T>(k, ptr, cap, src, wrap_sub_fix(dst, src, cap)) &*&
        RingArc_::<T>(k, ptr, cap, dst, len, vs)
    } else {
        RingArc_::<T>(k, ptr, cap, dst, len, vs) &*&
        ParkedRingArc_::<T>(k, ptr, cap, wrap_idx_fix(dst + len, cap), cap - wrap_sub_fix(dst, src, cap))
    };

pred WrapCopySrcDstOpt_<T>(is_zst: bool, k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize; vs: list<option<T>>) =
    if is_zst {
        vs == []
    } else {
        WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, vs)
    };

pred WrapCopyResultOpt_<T>(is_zst: bool, k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>) =
    if is_zst {
        true
    } else {
        WrapCopyResult_::<T>(k, ptr, cap, src, dst, len, vs)
    };

lem wrap_sub_simplify(dst: usize, src: usize, cap: usize)
    req 0 <= dst &*& dst < cap &*& 0 <= src &*& src < cap &*& cap <= isize::MAX;
    ens wrap_idx(wrapping_add_usize(std::num::wrapping_sub_usize(dst, src), cap), cap) == wrap_sub_fix(dst, src, cap);
{
}

lem wc_case1_prep<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& src + len <= cap &*& dst + len <= cap &*&
        WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, ?vs);
    ens CopySrcDst_::<T>(k, ptr, src, dst, len, vs);
{
    open WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, vs);
    let dist = wrap_sub_fix(dst, src, cap);
    open RingArc_::<T>(k, ptr, cap, src, len, vs);
    if dist >= len && cap - dist >= len {
        open ParkedRingArc_::<T>(k, ptr, cap, dst, len);
    } else if dist < len {
        open ParkedRingArc_::<T>(k, ptr, cap, src + len, dst - src);
        ptr_add_assoc::<T>(ptr, src, len);
    } else {
        open ParkedRingArc_::<T>(k, ptr, cap, dst, src - dst);
    }
    close CopySrcDst_::<T>(k, ptr, src, dst, len, vs);
}

lem wc_case1_finish<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& src + len <= cap &*& dst + len <= cap &*&
        CopyResult_::<T>(k, ptr, src, dst, len, vs);
    ens WrapCopyResultOpt_::<T>(false, k, ptr, cap, src, dst, len, vs);
{
    let dist = wrap_sub_fix(dst, src, cap);
    open CopyResult_::<T>(k, ptr, src, dst, len, vs);
    close RingArc_::<T>(k, ptr, cap, dst, len, vs);
    if dist >= len && cap - dist >= len {
        close ParkedRingArc_::<T>(k, ptr, cap, src, len);
    } else if dist < len {
        close ParkedRingArc_::<T>(k, ptr, cap, src, dst - src);
    } else {
        ptr_add_assoc::<T>(ptr, dst, len);
        close ParkedRingArc_::<T>(k, ptr, cap, dst + len, src - dst);
    }
    close WrapCopyResult_::<T>(k, ptr, cap, src, dst, len, vs);
    close WrapCopyResultOpt_::<T>(false, k, ptr, cap, src, dst, len, vs);
}

pred WcCase2Mid<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize;) =
    if cap - wrap_sub_fix(dst, src, cap) >= len {
        ParkedArrayAtLft_::<T>(k, ptr, len - (cap - dst))
    } else {
        ParkedArrayAtLft_::<T>(k, ptr, src)
    };

pred WcCase2After1<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize;) =
    if cap - wrap_sub_fix(dst, src, cap) >= len {
        ParkedArrayAtLft_::<T>(k, ptr + src, cap - dst)
    } else {
        CopyAdjLeft_::<T>(k, ptr, src + (cap - dst), 0, len - (cap - dst))
    };

lem wc_case2_prep<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& src + len <= cap &*& cap - dst < len &*& wrap_sub_fix(dst, src, cap) >= len &*&
        WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, ?vs);
    ens CopySrcDst_::<T>(k, ptr, src, dst, cap - dst, take(cap - dst, vs)) &*&
        array_at_lft_::<T>(k, ptr + (src + (cap - dst)), len - (cap - dst), drop(cap - dst, vs)) &*&
        WcCase2Mid::<T>(k, ptr, cap, src, dst, len) &*& length(vs) == len;
{
    let dst_pre = cap - dst;
    let dist = wrap_sub_fix(dst, src, cap);
    open WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, vs);
    open RingArc_::<T>(k, ptr, cap, src, len, vs);
    array_at_lft__split::<T>(ptr + src, dst_pre);
    ptr_add_assoc::<T>(ptr, src, dst_pre);
    if cap - dist >= len {
        open ParkedRingArc_::<T>(k, ptr, cap, dst, len);
    } else {
        open ParkedRingArc_::<T>(k, ptr, cap, dst, cap - dist);
    }
    close CopySrcDst_::<T>(k, ptr, src, dst, dst_pre, take(dst_pre, vs));
    close WcCase2Mid::<T>(k, ptr, cap, src, dst, len);
}

lem wc_case2_mid<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& src + len <= cap &*& cap - dst < len &*& wrap_sub_fix(dst, src, cap) >= len &*&
        length(vs) == len &*&
        CopyResult_::<T>(k, ptr, src, dst, cap - dst, take(cap - dst, vs)) &*&
        array_at_lft_::<T>(k, ptr + (src + (cap - dst)), len - (cap - dst), drop(cap - dst, vs)) &*&
        WcCase2Mid::<T>(k, ptr, cap, src, dst, len);
    ens array_at_lft_::<T>(k, ptr + dst, cap - dst, take(cap - dst, vs)) &*&
        CopySrcDst_::<T>(k, ptr, src + (cap - dst), 0, len - (cap - dst), drop(cap - dst, vs)) &*&
        WcCase2After1::<T>(k, ptr, cap, src, dst, len);
{
    let dst_pre = cap - dst;
    let dist = wrap_sub_fix(dst, src, cap);
    let s2 = src + dst_pre;
    let n2 = len - dst_pre;
    open CopyResult_::<T>(k, ptr, src, dst, dst_pre, take(dst_pre, vs));
    open WcCase2Mid::<T>(k, ptr, cap, src, dst, len);
    if cap - dist < len {
        ParkedArrayAtLft__join::<T>(k, ptr, src, dst_pre);
        prep_copy_left::<T>(k, ptr, s2, 0, n2);
    } else {
        close CopySrcDst_::<T>(k, ptr, s2, 0, n2, drop(dst_pre, vs));
    }
    close WcCase2After1::<T>(k, ptr, cap, src, dst, len);
}

lem wc_case2_finish<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& src + len <= cap &*& cap - dst < len &*& wrap_sub_fix(dst, src, cap) >= len &*&
        length(vs) == len &*&
        array_at_lft_::<T>(k, ptr + dst, cap - dst, take(cap - dst, vs)) &*&
        CopyResult_::<T>(k, ptr, src + (cap - dst), 0, len - (cap - dst), drop(cap - dst, vs)) &*&
        WcCase2After1::<T>(k, ptr, cap, src, dst, len);
    ens WrapCopyResultOpt_::<T>(false, k, ptr, cap, src, dst, len, vs);
{
    let dst_pre = cap - dst;
    let dist = wrap_sub_fix(dst, src, cap);
    let s2 = src + dst_pre;
    let n2 = len - dst_pre;
    open WcCase2After1::<T>(k, ptr, cap, src, dst, len);
    if cap - dist >= len {
        open CopyResult_::<T>(k, ptr, s2, 0, n2, drop(dst_pre, vs));
        close RingArc_::<T>(k, ptr, cap, dst, len, vs);
        ptr_add_assoc::<T>(ptr, src, dst_pre);
        ParkedArrayAtLft__join::<T>(k, ptr + src, dst_pre, n2);
        close ParkedRingArc_::<T>(k, ptr, cap, src, len);
    } else {
        finish_copy_left::<T>(k, ptr, s2, 0, n2, drop(dst_pre, vs));
        close RingArc_::<T>(k, ptr, cap, dst, len, vs);
        close ParkedRingArc_::<T>(k, ptr, cap, n2, cap - dist);
    }
    close WrapCopyResult_::<T>(k, ptr, cap, src, dst, len, vs);
    close WrapCopyResultOpt_::<T>(false, k, ptr, cap, src, dst, len, vs);
}

pred WcCase3Mid<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, len: usize;) =
    if src + len < cap {
        ParkedArrayAtLft_::<T>(k, ptr + (src + len), cap - (src + len))
    } else {
        true
    };

lem wc_case3_prep<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& src + len <= cap &*& cap - dst < len &*& wrap_sub_fix(dst, src, cap) < len &*&
        wrap_sub_fix(dst, src, cap) + len <= cap &*&
        WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, ?vs);
    ens array_at_lft_::<T>(k, ptr + src, cap - dst, take(cap - dst, vs)) &*&
        CopySrcDst_::<T>(k, ptr, src + (cap - dst), 0, len - (cap - dst), drop(cap - dst, vs)) &*&
        WcCase3Mid::<T>(k, ptr, cap, src, len) &*& length(vs) == len;
{
    let dst_pre = cap - dst;
    let dist = wrap_sub_fix(dst, src, cap);
    let s2 = src + dst_pre;
    let n2 = len - dst_pre;
    open WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, vs);
    open RingArc_::<T>(k, ptr, cap, src, len, vs);
    array_at_lft__split::<T>(ptr + src, dst_pre);
    ptr_add_assoc::<T>(ptr, src, dst_pre);
    open ParkedRingArc_::<T>(k, ptr, cap, wrap_idx_fix(src + len, cap), dist);
    close CopySrcDst_::<T>(k, ptr, s2, 0, n2, drop(dst_pre, vs));
    close WcCase3Mid::<T>(k, ptr, cap, src, len);
}

lem wc_case3_mid<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& src + len <= cap &*& cap - dst < len &*& wrap_sub_fix(dst, src, cap) < len &*&
        wrap_sub_fix(dst, src, cap) + len <= cap &*& length(vs) == len &*&
        array_at_lft_::<T>(k, ptr + src, cap - dst, take(cap - dst, vs)) &*&
        CopyResult_::<T>(k, ptr, src + (cap - dst), 0, len - (cap - dst), drop(cap - dst, vs)) &*&
        WcCase3Mid::<T>(k, ptr, cap, src, len);
    ens array_at_lft_::<T>(k, ptr, len - (cap - dst), drop(cap - dst, vs)) &*&
        CopySrcDst_::<T>(k, ptr, src, dst, cap - dst, take(cap - dst, vs)) &*&
        CopyAdjRight_::<T>(k, ptr, src, dst, cap - dst);
{
    let dst_pre = cap - dst;
    let s2 = src + dst_pre;
    let n2 = len - dst_pre;
    open CopyResult_::<T>(k, ptr, s2, 0, n2, drop(dst_pre, vs));
    open WcCase3Mid::<T>(k, ptr, cap, src, len);
    if src + len < cap {
        ptr_add_assoc::<T>(ptr, s2, n2);
        ParkedArrayAtLft__join::<T>(k, ptr + s2, n2, cap - (src + len));
    }
    ptr_add_assoc::<T>(ptr, src, dst_pre);
    prep_copy_right::<T>(k, ptr, src, dst, dst_pre);
}

pred WcCase4Mid<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize;) =
    if cap - wrap_sub_fix(dst, src, cap) >= len {
        ParkedArrayAtLft_::<T>(k, ptr + (dst + (cap - src)), len - (cap - src))
    } else {
        CopyAdjLeft_::<T>(k, ptr, src, dst, cap - src)
    };

pred WcCase4After1<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize;) =
    if cap - wrap_sub_fix(dst, src, cap) >= len {
        ParkedArrayAtLft_::<T>(k, ptr + src, cap - src)
    } else if dst + len < cap {
        ParkedArrayAtLft_::<T>(k, ptr + (dst + len), cap - (dst + len))
    } else {
        true
    };

lem wc_case4_prep<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& dst + len <= cap &*& wrap_sub_fix(dst, src, cap) >= len &*&
        WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, ?vs);
    ens CopySrcDst_::<T>(k, ptr, src, dst, cap - src, take(cap - src, vs)) &*&
        array_at_lft_::<T>(k, ptr, len - (cap - src), drop(cap - src, vs)) &*&
        WcCase4Mid::<T>(k, ptr, cap, src, dst, len) &*& length(vs) == len;
{
    let src_pre = cap - src;
    let dist = wrap_sub_fix(dst, src, cap);
    open WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, vs);
    open RingArc_::<T>(k, ptr, cap, src, len, vs);
    assert array_at_lft_::<T>(k, ptr + src, src_pre, ?vs1);
    assert array_at_lft_::<T>(k, ptr, len - src_pre, ?vs2);
    take_append(src_pre, vs1, vs2);
    drop_append(src_pre, vs1, vs2);
    if cap - dist >= len {
        open ParkedRingArc_::<T>(k, ptr, cap, dst, len);
        ParkedArrayAtLft__split::<T>(k, ptr + dst, len, src_pre);
        ptr_add_assoc::<T>(ptr, dst, src_pre);
        close CopySrcDst_::<T>(k, ptr, src, dst, src_pre, vs1);
    } else {
        open ParkedRingArc_::<T>(k, ptr, cap, dst, cap - dist);
        prep_copy_left::<T>(k, ptr, src, dst, src_pre);
    }
    close WcCase4Mid::<T>(k, ptr, cap, src, dst, len);
}

lem wc_case4_mid<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& dst + len <= cap &*& wrap_sub_fix(dst, src, cap) >= len &*&
        length(vs) == len &*&
        CopyResult_::<T>(k, ptr, src, dst, cap - src, take(cap - src, vs)) &*&
        array_at_lft_::<T>(k, ptr, len - (cap - src), drop(cap - src, vs)) &*&
        WcCase4Mid::<T>(k, ptr, cap, src, dst, len);
    ens array_at_lft_::<T>(k, ptr + dst, cap - src, take(cap - src, vs)) &*&
        CopySrcDst_::<T>(k, ptr, 0, dst + (cap - src), len - (cap - src), drop(cap - src, vs)) &*&
        WcCase4After1::<T>(k, ptr, cap, src, dst, len);
{
    let src_pre = cap - src;
    let dist = wrap_sub_fix(dst, src, cap);
    let n2 = len - src_pre;
    let d2 = dst + src_pre;
    open WcCase4Mid::<T>(k, ptr, cap, src, dst, len);
    if cap - dist < len {
        finish_copy_left::<T>(k, ptr, src, dst, src_pre, take(src_pre, vs));
        ptr_add_assoc::<T>(ptr, dst, src_pre);
        ParkedArrayAtLft__split::<T>(k, ptr + d2, cap - dist, n2);
        ptr_add_assoc::<T>(ptr, d2, n2);
        if dst + len == cap {
            ParkedArrayAtLft__drop_empty::<T>(k, ptr + (dst + len));
        }
    } else {
        open CopyResult_::<T>(k, ptr, src, dst, src_pre, take(src_pre, vs));
    }
    close CopySrcDst_::<T>(k, ptr, 0, d2, n2, drop(src_pre, vs));
    close WcCase4After1::<T>(k, ptr, cap, src, dst, len);
}

lem wc_case4_finish<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& dst + len <= cap &*& wrap_sub_fix(dst, src, cap) >= len &*&
        length(vs) == len &*&
        array_at_lft_::<T>(k, ptr + dst, cap - src, take(cap - src, vs)) &*&
        CopyResult_::<T>(k, ptr, 0, dst + (cap - src), len - (cap - src), drop(cap - src, vs)) &*&
        WcCase4After1::<T>(k, ptr, cap, src, dst, len);
    ens WrapCopyResultOpt_::<T>(false, k, ptr, cap, src, dst, len, vs);
{
    let src_pre = cap - src;
    let dist = wrap_sub_fix(dst, src, cap);
    let n2 = len - src_pre;
    let d2 = dst + src_pre;
    open CopyResult_::<T>(k, ptr, 0, d2, n2, drop(src_pre, vs));
    open WcCase4After1::<T>(k, ptr, cap, src, dst, len);
    ptr_add_assoc::<T>(ptr, dst, src_pre);
    array_at_lft__join::<T>(ptr + dst);
    close RingArc_::<T>(k, ptr, cap, dst, len, vs);
    if cap - dist >= len {
        close ParkedRingArc_::<T>(k, ptr, cap, src, len);
    } else if dst + len == cap {
        close ParkedRingArc_::<T>(k, ptr, cap, 0, cap - dist);
    } else {
        close ParkedRingArc_::<T>(k, ptr, cap, dst + len, cap - dist);
    }
    close WrapCopyResult_::<T>(k, ptr, cap, src, dst, len, vs);
    close WrapCopyResultOpt_::<T>(false, k, ptr, cap, src, dst, len, vs);
}

pred WcCase5S1<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs2: list<option<T>>) =
    array_at_lft_::<T>(k, ptr + src, cap - src, ?vs1) &*&
    vs == append(vs1, vs2) &*&
    CopyAdjRight_::<T>(k, ptr, 0, dst + (cap - src), len - (cap - src));

pred WcCase5S2<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs1: list<option<T>>) =
    array_at_lft_::<T>(k, ptr + (dst + (cap - src)), len - (cap - src), ?vs2) &*&
    vs == append(vs1, vs2) &*&
    ParkedArrayAtLft_::<T>(k, ptr, dst);

lem wc_case5_prep<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& dst + len <= cap &*& wrap_sub_fix(dst, src, cap) < len &*&
        wrap_sub_fix(dst, src, cap) + len <= cap &*&
        WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, ?vs);
    ens CopySrcDst_::<T>(k, ptr, 0, dst + (cap - src), len - (cap - src), ?vs2) &*&
        WcCase5S1::<T>(k, ptr, cap, src, dst, len, vs, vs2);
{
    let src_pre = cap - src;
    let dist = wrap_sub_fix(dst, src, cap);
    let n2 = len - src_pre;
    let d2 = dst + src_pre;
    open WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, vs);
    open RingArc_::<T>(k, ptr, cap, src, len, vs);
    assert array_at_lft_::<T>(k, ptr + src, src_pre, ?vs1);
    assert array_at_lft_::<T>(k, ptr, n2, ?vs2);
    open ParkedRingArc_::<T>(k, ptr, cap, n2, dist);
    prep_copy_right::<T>(k, ptr, 0, d2, n2);
    close WcCase5S1::<T>(k, ptr, cap, src, dst, len, vs, vs2);
}

lem wc_case5_mid<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs2: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& dst + len <= cap &*& wrap_sub_fix(dst, src, cap) < len &*&
        wrap_sub_fix(dst, src, cap) + len <= cap &*&
        CopyResult_::<T>(k, ptr, 0, dst + (cap - src), len - (cap - src), vs2) &*&
        WcCase5S1::<T>(k, ptr, cap, src, dst, len, vs, vs2);
    ens CopySrcDst_::<T>(k, ptr, src, dst, cap - src, ?vs1) &*&
        WcCase5S2::<T>(k, ptr, cap, src, dst, len, vs, vs1);
{
    let src_pre = cap - src;
    let n2 = len - src_pre;
    let d2 = dst + src_pre;
    open WcCase5S1::<T>(k, ptr, cap, src, dst, len, vs, vs2);
    assert array_at_lft_::<T>(k, ptr + src, src_pre, ?vs1);
    finish_copy_right::<T>(k, ptr, 0, d2, n2, vs2);
    ParkedArrayAtLft__split::<T>(k, ptr, d2, dst);
    close CopySrcDst_::<T>(k, ptr, src, dst, src_pre, vs1);
    close WcCase5S2::<T>(k, ptr, cap, src, dst, len, vs, vs1);
}

lem wc_case5_finish<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs1: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& dst + len <= cap &*& wrap_sub_fix(dst, src, cap) < len &*&
        wrap_sub_fix(dst, src, cap) + len <= cap &*&
        CopyResult_::<T>(k, ptr, src, dst, cap - src, vs1) &*&
        WcCase5S2::<T>(k, ptr, cap, src, dst, len, vs, vs1);
    ens WrapCopyResultOpt_::<T>(false, k, ptr, cap, src, dst, len, vs);
{
    let src_pre = cap - src;
    let dist = wrap_sub_fix(dst, src, cap);
    open WcCase5S2::<T>(k, ptr, cap, src, dst, len, vs, vs1);
    open CopyResult_::<T>(k, ptr, src, dst, src_pre, vs1);
    ptr_add_assoc::<T>(ptr, dst, src_pre);
    array_at_lft__join::<T>(ptr + dst);
    close RingArc_::<T>(k, ptr, cap, dst, len, vs);
    if dst == 0 {
        ParkedArrayAtLft__drop_empty::<T>(k, ptr);
    }
    close ParkedRingArc_::<T>(k, ptr, cap, src, dist);
    close WrapCopyResult_::<T>(k, ptr, cap, src, dst, len, vs);
    close WrapCopyResultOpt_::<T>(false, k, ptr, cap, src, dst, len, vs);
}

pred WcCase6S1<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs1: list<option<T>>) =
    array_at_lft_::<T>(k, ptr, (cap - dst) - (cap - src), ?vs2a) &*&
    array_at_lft_::<T>(k, ptr + ((cap - dst) - (cap - src)), len - (cap - dst), ?vs2b) &*&
    vs == append(vs1, append(vs2a, vs2b)) &*&
    CopyAdjLeft_::<T>(k, ptr, src, dst, cap - src);

pred WcCase6S2<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs2a: list<option<T>>) =
    array_at_lft_::<T>(k, ptr + dst, cap - src, ?vs1) &*&
    array_at_lft_::<T>(k, ptr + ((cap - dst) - (cap - src)), len - (cap - dst), ?vs2b) &*&
    vs == append(vs1, append(vs2a, vs2b));

pred WcCase6S3<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs2b: list<option<T>>) =
    array_at_lft_::<T>(k, ptr + dst, cap - dst, ?front) &*&
    vs == append(front, vs2b) &*&
    CopyAdjLeft_::<T>(k, ptr, (cap - dst) - (cap - src), 0, len - (cap - dst));

lem wc_case6_prep<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& cap - dst < len &*& wrap_sub_fix(dst, src, cap) >= len &*&
        cap - dst > cap - src &*& (cap - wrap_sub_fix(dst, src, cap)) + len <= cap &*&
        WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, ?vs);
    ens CopySrcDst_::<T>(k, ptr, src, dst, cap - src, ?vs1) &*&
        WcCase6S1::<T>(k, ptr, cap, src, dst, len, vs, vs1);
{
    let src_pre = cap - src;
    let dst_pre = cap - dst;
    let d6 = dst_pre - src_pre;
    open WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, vs);
    open RingArc_::<T>(k, ptr, cap, src, len, vs);
    assert array_at_lft_::<T>(k, ptr + src, src_pre, ?vs1);
    assert array_at_lft_::<T>(k, ptr, len - src_pre, ?vs2);
    array_at_lft__split::<T>(ptr, d6);
    open ParkedRingArc_::<T>(k, ptr, cap, dst, d6);
    prep_copy_left::<T>(k, ptr, src, dst, src_pre);
    close WcCase6S1::<T>(k, ptr, cap, src, dst, len, vs, vs1);
}

lem wc_case6_mid1<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs1: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& cap - dst < len &*& wrap_sub_fix(dst, src, cap) >= len &*&
        cap - dst > cap - src &*& (cap - wrap_sub_fix(dst, src, cap)) + len <= cap &*&
        CopyResult_::<T>(k, ptr, src, dst, cap - src, vs1) &*&
        WcCase6S1::<T>(k, ptr, cap, src, dst, len, vs, vs1);
    ens CopySrcDst_::<T>(k, ptr, 0, dst + (cap - src), (cap - dst) - (cap - src), ?vs2a) &*&
        WcCase6S2::<T>(k, ptr, cap, src, dst, len, vs, vs2a);
{
    let src_pre = cap - src;
    let dst_pre = cap - dst;
    let d6 = dst_pre - src_pre;
    open WcCase6S1::<T>(k, ptr, cap, src, dst, len, vs, vs1);
    assert array_at_lft_::<T>(k, ptr, d6, ?vs2a);
    finish_copy_left::<T>(k, ptr, src, dst, src_pre, vs1);
    close CopySrcDst_::<T>(k, ptr, 0, dst + src_pre, d6, vs2a);
    close WcCase6S2::<T>(k, ptr, cap, src, dst, len, vs, vs2a);
}

lem wc_case6_mid2<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs2a: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& cap - dst < len &*& wrap_sub_fix(dst, src, cap) >= len &*&
        cap - dst > cap - src &*& (cap - wrap_sub_fix(dst, src, cap)) + len <= cap &*&
        CopyResult_::<T>(k, ptr, 0, dst + (cap - src), (cap - dst) - (cap - src), vs2a) &*&
        WcCase6S2::<T>(k, ptr, cap, src, dst, len, vs, vs2a);
    ens CopySrcDst_::<T>(k, ptr, (cap - dst) - (cap - src), 0, len - (cap - dst), ?vs2b) &*&
        WcCase6S3::<T>(k, ptr, cap, src, dst, len, vs, vs2b);
{
    let src_pre = cap - src;
    let dst_pre = cap - dst;
    let d6 = dst_pre - src_pre;
    open WcCase6S2::<T>(k, ptr, cap, src, dst, len, vs, vs2a);
    assert array_at_lft_::<T>(k, ptr + dst, src_pre, ?vs1);
    assert array_at_lft_::<T>(k, ptr + d6, len - dst_pre, ?vs2b);
    open CopyResult_::<T>(k, ptr, 0, dst + src_pre, d6, vs2a);
    ptr_add_assoc::<T>(ptr, dst, src_pre);
    array_at_lft__join::<T>(ptr + dst);
    my_append_assoc(vs1, vs2a, vs2b);
    prep_copy_left::<T>(k, ptr, d6, 0, len - dst_pre);
    close WcCase6S3::<T>(k, ptr, cap, src, dst, len, vs, vs2b);
}

lem wc_case6_finish<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs2b: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& cap - dst < len &*& wrap_sub_fix(dst, src, cap) >= len &*&
        cap - dst > cap - src &*& (cap - wrap_sub_fix(dst, src, cap)) + len <= cap &*&
        CopyResult_::<T>(k, ptr, (cap - dst) - (cap - src), 0, len - (cap - dst), vs2b) &*&
        WcCase6S3::<T>(k, ptr, cap, src, dst, len, vs, vs2b);
    ens WrapCopyResultOpt_::<T>(false, k, ptr, cap, src, dst, len, vs);
{
    let src_pre = cap - src;
    let dst_pre = cap - dst;
    let d6 = dst_pre - src_pre;
    open WcCase6S3::<T>(k, ptr, cap, src, dst, len, vs, vs2b);
    finish_copy_left::<T>(k, ptr, d6, 0, len - dst_pre, vs2b);
    close RingArc_::<T>(k, ptr, cap, dst, len, vs);
    close ParkedRingArc_::<T>(k, ptr, cap, len - dst_pre, d6);
    close WrapCopyResult_::<T>(k, ptr, cap, src, dst, len, vs);
    close WrapCopyResultOpt_::<T>(false, k, ptr, cap, src, dst, len, vs);
}

pred WcCase7S1<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs2: list<option<T>>) =
    array_at_lft_::<T>(k, ptr + src, cap - dst, ?vs1a) &*&
    array_at_lft_::<T>(k, ptr + (cap - ((cap - src) - (cap - dst))), (cap - src) - (cap - dst), ?vs1b) &*&
    vs == append(append(vs1a, vs1b), vs2) &*&
    CopyAdjRight_::<T>(k, ptr, 0, (cap - src) - (cap - dst), len - (cap - src));

pred WcCase7S2<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs1b: list<option<T>>) =
    array_at_lft_::<T>(k, ptr + src, cap - dst, ?vs1a) &*&
    array_at_lft_::<T>(k, ptr + ((cap - src) - (cap - dst)), len - (cap - src), ?vs2) &*&
    vs == append(append(vs1a, vs1b), vs2);

pred WcCase7S3<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs1a: list<option<T>>) =
    array_at_lft_::<T>(k, ptr, len - (cap - dst), ?back) &*&
    vs == append(vs1a, back) &*&
    CopyAdjRight_::<T>(k, ptr, src, dst, cap - dst);

lem wc_case7_prep<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& cap - dst < len &*& wrap_sub_fix(dst, src, cap) < len &*&
        cap - src > cap - dst &*& wrap_sub_fix(dst, src, cap) + len <= cap &*&
        WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, ?vs);
    ens CopySrcDst_::<T>(k, ptr, 0, (cap - src) - (cap - dst), len - (cap - src), ?vs2) &*&
        WcCase7S1::<T>(k, ptr, cap, src, dst, len, vs, vs2);
{
    let src_pre = cap - src;
    let dst_pre = cap - dst;
    let d7 = src_pre - dst_pre;
    open WrapCopySrcDst_::<T>(k, ptr, cap, src, dst, len, vs);
    open RingArc_::<T>(k, ptr, cap, src, len, vs);
    assert array_at_lft_::<T>(k, ptr + src, src_pre, ?vs1);
    assert array_at_lft_::<T>(k, ptr, len - src_pre, ?vs2);
    array_at_lft__split::<T>(ptr + src, dst_pre);
    ptr_add_assoc::<T>(ptr, src, dst_pre);
    open ParkedRingArc_::<T>(k, ptr, cap, len - src_pre, d7);
    prep_copy_right::<T>(k, ptr, 0, d7, len - src_pre);
    close WcCase7S1::<T>(k, ptr, cap, src, dst, len, vs, vs2);
}

lem wc_case7_mid1<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs2: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& cap - dst < len &*& wrap_sub_fix(dst, src, cap) < len &*&
        cap - src > cap - dst &*& wrap_sub_fix(dst, src, cap) + len <= cap &*&
        CopyResult_::<T>(k, ptr, 0, (cap - src) - (cap - dst), len - (cap - src), vs2) &*&
        WcCase7S1::<T>(k, ptr, cap, src, dst, len, vs, vs2);
    ens CopySrcDst_::<T>(k, ptr, cap - ((cap - src) - (cap - dst)), 0, (cap - src) - (cap - dst), ?vs1b) &*&
        WcCase7S2::<T>(k, ptr, cap, src, dst, len, vs, vs1b);
{
    let src_pre = cap - src;
    let dst_pre = cap - dst;
    let d7 = src_pre - dst_pre;
    open WcCase7S1::<T>(k, ptr, cap, src, dst, len, vs, vs2);
    assert array_at_lft_::<T>(k, ptr + (cap - d7), d7, ?vs1b);
    finish_copy_right::<T>(k, ptr, 0, d7, len - src_pre, vs2);
    close CopySrcDst_::<T>(k, ptr, cap - d7, 0, d7, vs1b);
    close WcCase7S2::<T>(k, ptr, cap, src, dst, len, vs, vs1b);
}

lem wc_case7_mid2<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs1b: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& cap - dst < len &*& wrap_sub_fix(dst, src, cap) < len &*&
        cap - src > cap - dst &*& wrap_sub_fix(dst, src, cap) + len <= cap &*&
        CopyResult_::<T>(k, ptr, cap - ((cap - src) - (cap - dst)), 0, (cap - src) - (cap - dst), vs1b) &*&
        WcCase7S2::<T>(k, ptr, cap, src, dst, len, vs, vs1b);
    ens CopySrcDst_::<T>(k, ptr, src, dst, cap - dst, ?vs1a) &*&
        WcCase7S3::<T>(k, ptr, cap, src, dst, len, vs, vs1a);
{
    let src_pre = cap - src;
    let dst_pre = cap - dst;
    let d7 = src_pre - dst_pre;
    open WcCase7S2::<T>(k, ptr, cap, src, dst, len, vs, vs1b);
    assert array_at_lft_::<T>(k, ptr + src, dst_pre, ?vs1a);
    assert array_at_lft_::<T>(k, ptr + d7, len - src_pre, ?vs2);
    open CopyResult_::<T>(k, ptr, cap - d7, 0, d7, vs1b);
    array_at_lft__join::<T>(ptr);
    my_append_assoc(vs1a, vs1b, vs2);
    prep_copy_right::<T>(k, ptr, src, dst, dst_pre);
    close WcCase7S3::<T>(k, ptr, cap, src, dst, len, vs, vs1a);
}

lem wc_case7_finish<T>(k: lifetime_t, ptr: *T, cap: usize, src: usize, dst: usize, len: usize, vs: list<option<T>>, vs1a: list<option<T>>)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src != dst &*& 0 < len &*& cap - src < len &*& cap - dst < len &*& wrap_sub_fix(dst, src, cap) < len &*&
        cap - src > cap - dst &*& wrap_sub_fix(dst, src, cap) + len <= cap &*&
        CopyResult_::<T>(k, ptr, src, dst, cap - dst, vs1a) &*&
        WcCase7S3::<T>(k, ptr, cap, src, dst, len, vs, vs1a);
    ens WrapCopyResultOpt_::<T>(false, k, ptr, cap, src, dst, len, vs);
{
    let src_pre = cap - src;
    let dst_pre = cap - dst;
    let d7 = src_pre - dst_pre;
    open WcCase7S3::<T>(k, ptr, cap, src, dst, len, vs, vs1a);
    finish_copy_right::<T>(k, ptr, src, dst, dst_pre, vs1a);
    close RingArc_::<T>(k, ptr, cap, dst, len, vs);
    close ParkedRingArc_::<T>(k, ptr, cap, src, d7);
    close WrapCopyResult_::<T>(k, ptr, cap, src, dst, len, vs);
    close WrapCopyResultOpt_::<T>(false, k, ptr, cap, src, dst, len, vs);
}

lem RingArc__split<T>(k: lifetime_t, ptr: *T, cap: usize, start: usize, n: usize, m: usize)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 < m &*& m < n &*&
        RingArc_::<T>(k, ptr, cap, start, n, ?vs);
    ens RingArc_::<T>(k, ptr, cap, start, m, take(m, vs)) &*&
        RingArc_::<T>(k, ptr, cap, wrap_idx_fix(start + m, cap), n - m, drop(m, vs)) &*&
        length(vs) == n;
{
    open RingArc_::<T>(k, ptr, cap, start, n, vs);
    if start + n <= cap {
        array_at_lft__split::<T>(ptr + start, m);
        ptr_add_assoc::<T>(ptr, start, m);
        close RingArc_::<T>(k, ptr, cap, start, m, take(m, vs));
        close RingArc_::<T>(k, ptr, cap, start + m, n - m, drop(m, vs));
    } else {
        assert array_at_lft_::<T>(k, ptr + start, cap - start, ?front);
        assert array_at_lft_::<T>(k, ptr, start + n - cap, ?back);
        if start + m < cap {
            array_at_lft__split::<T>(ptr + start, m);
            ptr_add_assoc::<T>(ptr, start, m);
            my_take_append_le(m, front, back);
            close RingArc_::<T>(k, ptr, cap, start, m, take(m, vs));
            close RingArc_::<T>(k, ptr, cap, start + m, n - m, drop(m, vs));
        } else if start + m == cap {
            take_append(cap - start, front, back);
            drop_append(cap - start, front, back);
            close RingArc_::<T>(k, ptr, cap, start, m, front);
            close RingArc_::<T>(k, ptr, cap, 0, n - m, back);
        } else {
            let m2 = start + m - cap;
            array_at_lft__split::<T>(ptr, m2);
            my_take_append_ge(m, front, back);
            close RingArc_::<T>(k, ptr, cap, start, m, append(front, take(m2, back)));
            close RingArc_::<T>(k, ptr, cap, m2, n - m, drop(m2, back));
        }
    }
}

lem RingArc__join<T>(k: lifetime_t, ptr: *T, cap: usize, start: usize, n1: usize, n2: usize)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 < n1 &*& 0 < n2 &*& n1 + n2 <= cap &*&
        RingArc_::<T>(k, ptr, cap, start, n1, ?vs1) &*&
        RingArc_::<T>(k, ptr, cap, wrap_idx_fix(start + n1, cap), n2, ?vs2);
    ens RingArc_::<T>(k, ptr, cap, start, n1 + n2, append(vs1, vs2));
{
    open RingArc_::<T>(k, ptr, cap, start, n1, vs1);
    open RingArc_::<T>(k, ptr, cap, wrap_idx_fix(start + n1, cap), n2, vs2);
    if start + n1 + n2 <= cap {
        ptr_add_assoc::<T>(ptr, start, n1);
        array_at_lft__join::<T>(ptr + start);
        close RingArc_::<T>(k, ptr, cap, start, n1 + n2, append(vs1, vs2));
    } else if start + n1 < cap {
        assert array_at_lft_::<T>(k, ptr + start + n1, cap - (start + n1), ?f2);
        assert array_at_lft_::<T>(k, ptr, start + n1 + n2 - cap, ?b2);
        ptr_add_assoc::<T>(ptr, start, n1);
        array_at_lft__join::<T>(ptr + start);
        my_append_assoc(vs1, f2, b2);
        close RingArc_::<T>(k, ptr, cap, start, n1 + n2, append(vs1, vs2));
    } else if start + n1 == cap {
        close RingArc_::<T>(k, ptr, cap, start, n1 + n2, append(vs1, vs2));
    } else {
        assert array_at_lft_::<T>(k, ptr + start, cap - start, ?f1);
        assert array_at_lft_::<T>(k, ptr, start + n1 - cap, ?b1);
        array_at_lft__join::<T>(ptr);
        my_append_assoc(f1, b1, vs2);
        close RingArc_::<T>(k, ptr, cap, start, n1 + n2, append(vs1, vs2));
    }
}

lem ParkedRingArc__split<T>(k: lifetime_t, ptr: *T, cap: usize, start: usize, n: usize, m: usize)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 < m &*& m < n &*&
        ParkedRingArc_::<T>(k, ptr, cap, start, n);
    ens ParkedRingArc_::<T>(k, ptr, cap, start, m) &*&
        ParkedRingArc_::<T>(k, ptr, cap, wrap_idx_fix(start + m, cap), n - m);
{
    open ParkedRingArc_::<T>(k, ptr, cap, start, n);
    if start + n <= cap {
        ParkedArrayAtLft__split::<T>(k, ptr + start, n, m);
        ptr_add_assoc::<T>(ptr, start, m);
        close ParkedRingArc_::<T>(k, ptr, cap, start, m);
        close ParkedRingArc_::<T>(k, ptr, cap, start + m, n - m);
    } else if start + m < cap {
        ParkedArrayAtLft__split::<T>(k, ptr + start, cap - start, m);
        ptr_add_assoc::<T>(ptr, start, m);
        close ParkedRingArc_::<T>(k, ptr, cap, start, m);
        close ParkedRingArc_::<T>(k, ptr, cap, start + m, n - m);
    } else if start + m == cap {
        close ParkedRingArc_::<T>(k, ptr, cap, start, m);
        close ParkedRingArc_::<T>(k, ptr, cap, 0, n - m);
    } else {
        let m2 = start + m - cap;
        ParkedArrayAtLft__split::<T>(k, ptr, start + n - cap, m2);
        close ParkedRingArc_::<T>(k, ptr, cap, start, m);
        close ParkedRingArc_::<T>(k, ptr, cap, m2, n - m);
    }
}

lem ParkedRingArc__join<T>(k: lifetime_t, ptr: *T, cap: usize, start: usize, n1: usize, n2: usize)
    req std::mem::size_of::<T>() != 0 &*& 0 < cap &*& 0 < n1 &*& 0 < n2 &*& n1 + n2 <= cap &*&
        ParkedRingArc_::<T>(k, ptr, cap, start, n1) &*&
        ParkedRingArc_::<T>(k, ptr, cap, wrap_idx_fix(start + n1, cap), n2);
    ens ParkedRingArc_::<T>(k, ptr, cap, start, n1 + n2);
{
    open ParkedRingArc_::<T>(k, ptr, cap, start, n1);
    open ParkedRingArc_::<T>(k, ptr, cap, wrap_idx_fix(start + n1, cap), n2);
    if start + n1 + n2 <= cap {
        ptr_add_assoc::<T>(ptr, start, n1);
        ParkedArrayAtLft__join::<T>(k, ptr + start, n1, n2);
        close ParkedRingArc_::<T>(k, ptr, cap, start, n1 + n2);
    } else if start + n1 < cap {
        ptr_add_assoc::<T>(ptr, start, n1);
        ParkedArrayAtLft__join::<T>(k, ptr + start, n1, cap - (start + n1));
        close ParkedRingArc_::<T>(k, ptr, cap, start, n1 + n2);
    } else if start + n1 == cap {
        close ParkedRingArc_::<T>(k, ptr, cap, start, n1 + n2);
    } else {
        ParkedArrayAtLft__join::<T>(k, ptr, start + n1 - cap, n2);
        close ParkedRingArc_::<T>(k, ptr, cap, start, n1 + n2);
    }
}

lem RingBuf_to_arcs<T>(lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize)
    req std::mem::size_of::<T>() != 0 &*& 0 < len &*& len <= cap &*&
        RingBuf::<T>(lft, t, ptr, cap, head, len);
    ens foreach(?elems, own::<T>(t)) &*& length(elems) == len &*&
        RingArc_::<T>(lft, ptr, cap, head, len, map(some, elems)) &*&
        ParkedRingArc_::<T>(lft, ptr, cap, wrap_idx_fix(head + len, cap), cap - len);
{
    open RingBuf::<T>(lft, t, ptr, cap, head, len);
    if head + len <= cap {
        assert array_at_lft::<T>(lft, ptr + head, len, ?elems);
        array_at_lft_to_array_at_lft_::<T>(ptr + head);
        close RingArc_::<T>(lft, ptr, cap, head, len, map(some, elems));
        if head + len == cap {
            open array_at_lft_::<T>(lft, ptr + head + len, 0, _);
            close ParkedArrayAtLft_::<T>(lft, ptr, head);
            close ParkedRingArc_::<T>(lft, ptr, cap, 0, cap - len);
        } else if head == 0 {
            open array_at_lft_::<T>(lft, ptr, 0, _);
            close ParkedArrayAtLft_::<T>(lft, ptr + len, cap - len);
            close ParkedRingArc_::<T>(lft, ptr, cap, len, cap - len);
        } else {
            close ParkedArrayAtLft_::<T>(lft, ptr + head + len, cap - head - len);
            close ParkedArrayAtLft_::<T>(lft, ptr, head);
            close ParkedRingArc_::<T>(lft, ptr, cap, head + len, cap - len);
        }
    } else {
        assert array_at_lft::<T>(lft, ptr, head + len - cap, ?back);
        assert array_at_lft::<T>(lft, ptr + head, cap - head, ?front);
        array_at_lft_to_array_at_lft_::<T>(ptr + head);
        array_at_lft_to_array_at_lft_::<T>(ptr);
        my_map_append(some, front, back);
        foreach_append(front, back);
        close RingArc_::<T>(lft, ptr, cap, head, len, map(some, append(front, back)));
        close ParkedArrayAtLft_::<T>(lft, ptr + (head + len - cap), cap - len);
        close ParkedRingArc_::<T>(lft, ptr, cap, head + len - cap, cap - len);
    }
}

lem arcs_to_RingBuf<T>(lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize, elems: list<T>)
    req std::mem::size_of::<T>() != 0 &*& 0 < len &*& len <= cap &*&
        RingArc_::<T>(lft, ptr, cap, head, len, map(some, elems)) &*&
        foreach(elems, own::<T>(t)) &*& length(elems) == len &*&
        ParkedRingArc_::<T>(lft, ptr, cap, wrap_idx_fix(head + len, cap), cap - len);
    ens RingBuf::<T>(lft, t, ptr, cap, head, len);
{
    open RingArc_::<T>(lft, ptr, cap, head, len, map(some, elems));
    open ParkedRingArc_::<T>(lft, ptr, cap, wrap_idx_fix(head + len, cap), cap - len);
    if head + len <= cap {
        array_at_lft__to_array_at_lft::<T>(ptr + head, elems);
        if head + len == cap {
            open ParkedArrayAtLft_::<T>(lft, ptr, head);
            ptr_add_assoc::<T>(ptr, head, len);
            close array_at_lft_::<T>(lft, ptr + head + len, 0, []);
            close RingBuf::<T>(lft, t, ptr, cap, head, len);
        } else if head == 0 {
            open ParkedArrayAtLft_::<T>(lft, ptr + len, cap - len);
            close array_at_lft_::<T>(lft, ptr, 0, []);
            close RingBuf::<T>(lft, t, ptr, cap, head, len);
        } else {
            open ParkedArrayAtLft_::<T>(lft, ptr + head + len, cap - head - len);
            open ParkedArrayAtLft_::<T>(lft, ptr, head);
            close RingBuf::<T>(lft, t, ptr, cap, head, len);
        }
    } else {
        assert array_at_lft_::<T>(lft, ptr + head, cap - head, ?f_opt);
        assert array_at_lft_::<T>(lft, ptr, head + len - cap, ?b_opt);
        my_map_take_drop(some, cap - head, elems);
        my_length_map(some, elems);
        take_append(cap - head, f_opt, b_opt);
        drop_append(cap - head, f_opt, b_opt);
        let front = take(cap - head, elems);
        let back = drop(cap - head, elems);
        array_at_lft__to_array_at_lft::<T>(ptr + head, front);
        array_at_lft__to_array_at_lft::<T>(ptr, back);
        foreach_split(elems, own::<T>(t), cap - head);
        open ParkedArrayAtLft_::<T>(lft, ptr + (head + len - cap), cap - len);
        close RingBuf::<T>(lft, t, ptr, cap, head, len);
    }
}

pred RotateLeftCtx<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize, mid: usize, vs: list<option<T>>) =
    if is_zst {
        RingBuf::<T>(lft, t, ptr, cap, head, len) &*& vs == []
    } else if mid == 0 {
        RingBuf::<T>(lft, t, ptr, cap, head, len) &*& vs == []
    } else {
        foreach(?es, own::<T>(t)) &*& length(es) == len &*&
        vs == map(some, take(mid, es)) &*&
        RingArc_::<T>(lft, ptr, cap, wrap_idx_fix(head + mid, cap), len - mid, map(some, drop(mid, es))) &*&
        if mid < cap - len {
            ParkedRingArc_::<T>(lft, ptr, cap, wrap_idx_fix(wrap_idx_fix(head + len, cap) + mid, cap), cap - len - mid)
        } else {
            true
        }
    };

lem rotate_left_prep<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize, mid: usize)
    req is_zst == (std::mem::size_of::<T>() == 0) &*&
        (if is_zst { cap == usize::MAX } else { cap <= isize::MAX }) &*&
        (if cap == 0 { head == 0 } else { 0 <= head &*& head < cap }) &*&
        0 <= mid &*& mid * 2 <= len &*& len <= cap &*&
        RingBuf::<T>(lft, t, ptr, cap, head, len);
    ens WrapCopySrcDstOpt_::<T>(is_zst, lft, ptr, cap, head, wrap_idx(wrapping_add_usize(head, len), cap), mid, ?vs) &*&
        RotateLeftCtx::<T>(is_zst, lft, t, ptr, cap, head, len, mid, vs);
{
    let dst_idx = wrap_idx(wrapping_add_usize(head, len), cap);
    if is_zst {
        close WrapCopySrcDstOpt_::<T>(true, lft, ptr, cap, head, dst_idx, mid, []);
        close RotateLeftCtx::<T>(true, lft, t, ptr, cap, head, len, mid, []);
    } else if mid == 0 {
        open RingBuf::<T>(lft, t, ptr, cap, head, len);
        close array_at_lft_::<T>(lft, ptr + head, 0, []);
        close RingArc_::<T>(lft, ptr, cap, head, 0, []);
        close RingBuf::<T>(lft, t, ptr, cap, head, len);
        close WrapCopySrcDst_::<T>(lft, ptr, cap, head, dst_idx, 0, []);
        close WrapCopySrcDstOpt_::<T>(false, lft, ptr, cap, head, dst_idx, 0, []);
        close RotateLeftCtx::<T>(false, lft, t, ptr, cap, head, len, 0, []);
    } else {
        RingBuf_to_arcs::<T>(lft, t, ptr, cap, head, len);
        assert foreach(?es, own::<T>(t));
        RingArc__split::<T>(lft, ptr, cap, head, len, mid);
        my_map_take_drop(some, mid, es);
        if len == cap {
            open ParkedRingArc_::<T>(lft, ptr, cap, dst_idx, 0);
            ParkedArrayAtLft__drop_empty::<T>(lft, ptr + dst_idx);
        } else if mid < cap - len {
            ParkedRingArc__split::<T>(lft, ptr, cap, dst_idx, cap - len, mid);
        }
        close WrapCopySrcDst_::<T>(lft, ptr, cap, head, dst_idx, mid, map(some, take(mid, es)));
        close WrapCopySrcDstOpt_::<T>(false, lft, ptr, cap, head, dst_idx, mid, map(some, take(mid, es)));
        close RotateLeftCtx::<T>(false, lft, t, ptr, cap, head, len, mid, map(some, take(mid, es)));
    }
}

lem rotate_left_finish<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, new_head: usize, len: usize, mid: usize, vs: list<option<T>>)
    req is_zst == (std::mem::size_of::<T>() == 0) &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        (if is_zst { cap == usize::MAX } else { cap <= isize::MAX }) &*&
        0 <= mid &*& mid * 2 <= len &*& len <= cap &*&
        new_head == wrap_idx(wrapping_add_usize(head, mid), cap) &*&
        (if cap == 0 { head == 0 &*& new_head == 0 } else { 0 <= head &*& head < cap &*& 0 <= new_head &*& new_head < cap }) &*&
        WrapCopyResultOpt_::<T>(is_zst, lft, ptr, cap, head, wrap_idx(wrapping_add_usize(head, len), cap), mid, vs) &*&
        RotateLeftCtx::<T>(is_zst, lft, t, ptr, cap, head, len, mid, vs);
    ens RingBuf::<T>(lft, t, ptr, cap, new_head, len);
{
    let dst_idx = wrap_idx(wrapping_add_usize(head, len), cap);
    open RotateLeftCtx::<T>(is_zst, lft, t, ptr, cap, head, len, mid, vs);
    if is_zst {
        open WrapCopyResultOpt_::<T>(true, lft, ptr, cap, head, dst_idx, mid, vs);
        ZST_RingBuf_rehead::<T>(lft, t, ptr, cap, head, new_head, len);
    } else if mid == 0 {
        open WrapCopyResultOpt_::<T>(false, lft, ptr, cap, head, dst_idx, 0, vs);
        open WrapCopyResult_::<T>(lft, ptr, cap, head, dst_idx, 0, vs);
        open RingArc_::<T>(lft, ptr, cap, head, 0, vs);
        open array_at_lft_::<T>(lft, ptr + head, 0, vs);
    } else {
        assert foreach(?es, own::<T>(t));
        open WrapCopyResultOpt_::<T>(false, lft, ptr, cap, head, dst_idx, mid, vs);
        open WrapCopyResult_::<T>(lft, ptr, cap, head, dst_idx, mid, vs);
        RingArc__join::<T>(lft, ptr, cap, new_head, len - mid, mid);
        let a_part = take(mid, es);
        let b_part = drop(mid, es);
        my_map_append(some, b_part, a_part);
        foreach_split(es, own::<T>(t), mid);
        foreach_append(b_part, a_part);
        if len == cap {
            RingArc__mk_empty_parked::<T>(lft, ptr, cap, new_head, len);
        } else if mid < cap - len {
            ParkedRingArc__join::<T>(lft, ptr, cap, wrap_idx_fix(dst_idx + mid, cap), cap - len - mid, mid);
        }
        arcs_to_RingBuf::<T>(lft, t, ptr, cap, new_head, len, append(b_part, a_part));
    }
}

pred RotateRightCtx<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, new_head: usize, len: usize, k: usize, vs: list<option<T>>) =
    if is_zst {
        RingBuf::<T>(lft, t, ptr, cap, head, len) &*& vs == []
    } else if k == 0 {
        RingBuf::<T>(lft, t, ptr, cap, head, len) &*& vs == []
    } else {
        foreach(?es, own::<T>(t)) &*& length(es) == len &*&
        vs == map(some, drop(len - k, es)) &*&
        RingArc_::<T>(lft, ptr, cap, head, len - k, map(some, take(len - k, es))) &*&
        if k < cap - len {
            ParkedRingArc_::<T>(lft, ptr, cap, wrap_idx_fix(head + len, cap), cap - len - k)
        } else {
            true
        }
    };

lem rotate_right_prep<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, new_head: usize, len: usize, k: usize)
    req is_zst == (std::mem::size_of::<T>() == 0) &*&
        (if is_zst { cap == usize::MAX } else { cap <= isize::MAX }) &*&
        0 <= k &*& k * 2 <= len &*& len <= cap &*&
        (if cap == 0 { head == 0 &*& new_head == 0 } else { 0 <= head &*& head < cap &*& 0 <= new_head &*& new_head < cap }) &*&
        (if is_zst || cap == 0 { true } else { new_head == wrap_sub_fix(head, k, cap) }) &*&
        RingBuf::<T>(lft, t, ptr, cap, head, len);
    ens WrapCopySrcDstOpt_::<T>(is_zst, lft, ptr, cap, wrap_idx(wrapping_add_usize(new_head, len), cap), new_head, k, ?vs) &*&
        RotateRightCtx::<T>(is_zst, lft, t, ptr, cap, head, new_head, len, k, vs);
{
    let src_idx = wrap_idx(wrapping_add_usize(new_head, len), cap);
    if is_zst {
        close WrapCopySrcDstOpt_::<T>(true, lft, ptr, cap, src_idx, new_head, k, []);
        close RotateRightCtx::<T>(true, lft, t, ptr, cap, head, new_head, len, k, []);
    } else if k == 0 {
        open RingBuf::<T>(lft, t, ptr, cap, head, len);
        if head + len < cap {
            ptr_add_assoc::<T>(ptr, head, len);
        }
        close array_at_lft_::<T>(lft, ptr + src_idx, 0, []);
        close RingArc_::<T>(lft, ptr, cap, src_idx, 0, []);
        close RingBuf::<T>(lft, t, ptr, cap, head, len);
        close WrapCopySrcDst_::<T>(lft, ptr, cap, src_idx, new_head, 0, []);
        close WrapCopySrcDstOpt_::<T>(false, lft, ptr, cap, src_idx, new_head, 0, []);
        close RotateRightCtx::<T>(false, lft, t, ptr, cap, head, new_head, len, 0, []);
    } else {
        RingBuf_to_arcs::<T>(lft, t, ptr, cap, head, len);
        assert foreach(?es, own::<T>(t));
        RingArc__split::<T>(lft, ptr, cap, head, len, len - k);
        my_map_take_drop(some, len - k, es);
        if len == cap {
            open ParkedRingArc_::<T>(lft, ptr, cap, wrap_idx_fix(head + len, cap), 0);
            ParkedArrayAtLft__drop_empty::<T>(lft, ptr + wrap_idx_fix(head + len, cap));
        } else if k < cap - len {
            ParkedRingArc__split::<T>(lft, ptr, cap, wrap_idx_fix(head + len, cap), cap - len, cap - len - k);
        }
        close WrapCopySrcDst_::<T>(lft, ptr, cap, src_idx, new_head, k, map(some, drop(len - k, es)));
        close WrapCopySrcDstOpt_::<T>(false, lft, ptr, cap, src_idx, new_head, k, map(some, drop(len - k, es)));
        close RotateRightCtx::<T>(false, lft, t, ptr, cap, head, new_head, len, k, map(some, drop(len - k, es)));
    }
}

lem rotate_right_finish<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, new_head: usize, len: usize, k: usize, vs: list<option<T>>)
    req is_zst == (std::mem::size_of::<T>() == 0) &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        (if is_zst { cap == usize::MAX } else { cap <= isize::MAX }) &*&
        0 <= k &*& k * 2 <= len &*& len <= cap &*&
        (if cap == 0 { head == 0 &*& new_head == 0 } else { 0 <= head &*& head < cap &*& 0 <= new_head &*& new_head < cap }) &*&
        (if is_zst || cap == 0 { true } else { new_head == wrap_sub_fix(head, k, cap) }) &*&
        WrapCopyResultOpt_::<T>(is_zst, lft, ptr, cap, wrap_idx(wrapping_add_usize(new_head, len), cap), new_head, k, vs) &*&
        RotateRightCtx::<T>(is_zst, lft, t, ptr, cap, head, new_head, len, k, vs);
    ens RingBuf::<T>(lft, t, ptr, cap, new_head, len);
{
    let src_idx = wrap_idx(wrapping_add_usize(new_head, len), cap);
    open RotateRightCtx::<T>(is_zst, lft, t, ptr, cap, head, new_head, len, k, vs);
    if is_zst {
        open WrapCopyResultOpt_::<T>(true, lft, ptr, cap, src_idx, new_head, k, vs);
        ZST_RingBuf_rehead::<T>(lft, t, ptr, cap, head, new_head, len);
    } else if k == 0 {
        open WrapCopyResultOpt_::<T>(false, lft, ptr, cap, src_idx, new_head, 0, vs);
        open WrapCopyResult_::<T>(lft, ptr, cap, src_idx, new_head, 0, vs);
        open RingArc_::<T>(lft, ptr, cap, src_idx, 0, vs);
        open array_at_lft_::<T>(lft, ptr + src_idx, 0, vs);
    } else {
        assert foreach(?es, own::<T>(t));
        open WrapCopyResultOpt_::<T>(false, lft, ptr, cap, src_idx, new_head, k, vs);
        open WrapCopyResult_::<T>(lft, ptr, cap, src_idx, new_head, k, vs);
        RingArc__join::<T>(lft, ptr, cap, new_head, k, len - k);
        let a_part = take(len - k, es);
        let b_part = drop(len - k, es);
        my_map_append(some, b_part, a_part);
        foreach_split(es, own::<T>(t), len - k);
        foreach_append(b_part, a_part);
        if len == cap {
            RingArc__mk_empty_parked::<T>(lft, ptr, cap, new_head, len);
        } else if k < cap - len {
            ParkedRingArc__join::<T>(lft, ptr, cap, src_idx, k, cap - len - k);
        }
        arcs_to_RingBuf::<T>(lft, t, ptr, cap, new_head, len, append(b_part, a_part));
    }
}

pred IterBound<I>(t: thread_id_t, it: I; max_len: usize);
pred IterBoundRem<I>(t: thread_id_t, it: I, total_max: usize, take_n: usize;);
pred IterExhausted(t: thread_id_t, k: usize;) = true;
pred WriteIterGuardDropToken<T, A>(t: thread_id_t, deque: *VecDeque<T, A>, alloc_id: alloc_id_t, buf_ptr: *T, cap: usize, head: usize, len0: usize, written: usize;);

lem RingBuf_ptr_limits<T>(lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize)
    req RingBuf::<T>(lft, t, ptr, cap, head, len);
    ens RingBuf::<T>(lft, t, ptr, cap, head, len) &*& pointer_within_limits(ptr) == true;
{
    open RingBuf::<T>(lft, t, ptr, cap, head, len);
    if head + len <= cap {
        array_at_lft__inv::<T>();
    } else {
        array_at_lft_inv::<T>();
    }
    close RingBuf::<T>(lft, t, ptr, cap, head, len);
}

lem ZST_RingBuf_append<T>(lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len0: usize, k: usize)
    req std::mem::size_of::<T>() == 0 &*& ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        RingBuf::<T>(lft, t, ptr, cap, head, len0) &*&
        array_at_lft::<T>(lft, ptr, k, ?es) &*& foreach(es, own::<T>(t)) &*&
        0 <= k &*& len0 + k <= cap;
    ens RingBuf::<T>(lft, t, ptr, cap, head, len0 + k);
{
    close ParkedArrayAtLft::<T>(lft, ptr, k, es);
    open RingBuf::<T>(lft, t, ptr, cap, head, len0);
    if head + len0 <= cap {
        leak array_at_lft_::<T>(lft, ptr, head, _);
        leak array_at_lft_::<T>(lft, ptr + head + len0, cap - head - len0, _);
    } else {
        leak array_at_lft_::<T>(lft, ptr + (head + len0 - cap), cap - len0, _);
        assert array_at_lft(lft, ptr, head + len0 - cap, ?back0);
        assert array_at_lft(lft, ptr + head, cap - head, ?front0);
        array_at_lft_join(ptr);
        foreach_append(front0, back0);
    }
    assert array_at_lft(lft, ptr, len0, ?all0);
    open ParkedArrayAtLft::<T>(lft, ptr, k, es);
    array_at_lft_join(ptr);
    foreach_append(es, all0);
    let new_len = len0 + k;
    let all1 = append(es, all0);
    if head + new_len <= cap {
        close array_at_lft_::<u8>(lft, ptr as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_::<T>(ptr, head);
        close array_at_lft_::<u8>(lft, ptr as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_::<T>(ptr + head + new_len, cap - head - new_len);
        close RingBuf::<T>(lft, t, ptr, cap, head, new_len);
    } else {
        array_at_lft_split(ptr, head + new_len - cap);
        foreach_split(all1, own::<T>(t), head + new_len - cap);
        close array_at_lft_::<u8>(lft, ptr as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_::<T>(ptr + (head + new_len - cap), cap - new_len);
        close RingBuf::<T>(lft, t, ptr, cap, head, new_len);
    }
}

pred WriteIterNoWrapCtx<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len0: usize, dst_idx: usize, len: usize) =
    if is_zst {
        RingBuf::<T>(lft, t, ptr, cap, head, len0)
    } else if head + len0 == cap {
        array_at_lft::<T>(lft, ptr + head, len0, ?vs0) &*& foreach(vs0, own::<T>(t)) &*&
        ParkedArrayAtLft_::<T>(lft, ptr + len, head - len)
    } else if head + len0 < cap {
        ParkedArrayAtLft_::<T>(lft, ptr, head) &*&
        array_at_lft::<T>(lft, ptr + head, len0, ?vs0) &*& foreach(vs0, own::<T>(t)) &*&
        ParkedArrayAtLft_::<T>(lft, ptr + (dst_idx + len), cap - dst_idx - len)
    } else {
        array_at_lft::<T>(lft, ptr, dst_idx, ?back0) &*& foreach(back0, own::<T>(t)) &*&
        ParkedArrayAtLft_::<T>(lft, ptr + (dst_idx + len), cap - len0 - len) &*&
        array_at_lft::<T>(lft, ptr + head, cap - head, ?front0) &*& foreach(front0, own::<T>(t))
    };

lem write_iter_nowrap_prep<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len0: usize, dst_idx: usize, len: usize)
    req is_zst == (std::mem::size_of::<T>() == 0) &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        (if is_zst { cap == usize::MAX } else { cap <= isize::MAX }) &*&
        RingBuf::<T>(lft, t, ptr, cap, head, len0) &*&
        0 <= len &*& len0 + len <= cap &*&
        dst_idx == wrap_idx(wrapping_add_usize(head, len0), cap) &*&
        cap - dst_idx >= len;
    ens array_at_lft_::<T>(lft, ptr + dst_idx, len, _) &*&
        WriteIterNoWrapCtx::<T>(is_zst, lft, t, ptr, cap, head, len0, dst_idx, len);
{
    if is_zst {
        RingBuf_ptr_limits::<T>(lft, t, ptr, cap, head, len0);
        close array_at_lft_::<u8>(lft, ptr as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_::<T>(ptr + dst_idx, len);
        close WriteIterNoWrapCtx::<T>(true, lft, t, ptr, cap, head, len0, dst_idx, len);
    } else {
        open RingBuf::<T>(lft, t, ptr, cap, head, len0);
        if head + len0 == cap {
            array_at_lft__split::<T>(ptr, len);
            open array_at_lft_::<T>(lft, ptr + head + len0, 0, _);
            close ParkedArrayAtLft_::<T>(lft, ptr + len, head - len);
            close WriteIterNoWrapCtx::<T>(false, lft, t, ptr, cap, head, len0, dst_idx, len);
        } else if head + len0 < cap {
            ptr_add_assoc::<T>(ptr, head, len0);
            array_at_lft__split::<T>(ptr + dst_idx, len);
            ptr_add_assoc::<T>(ptr, dst_idx, len);
            close ParkedArrayAtLft_::<T>(lft, ptr, head);
            close ParkedArrayAtLft_::<T>(lft, ptr + (dst_idx + len), cap - dst_idx - len);
            close WriteIterNoWrapCtx::<T>(false, lft, t, ptr, cap, head, len0, dst_idx, len);
        } else {
            array_at_lft__split::<T>(ptr + dst_idx, len);
            ptr_add_assoc::<T>(ptr, dst_idx, len);
            close ParkedArrayAtLft_::<T>(lft, ptr + (dst_idx + len), cap - len0 - len);
            close WriteIterNoWrapCtx::<T>(false, lft, t, ptr, cap, head, len0, dst_idx, len);
        }
    }
}

lem write_iter_nowrap_finish<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len0: usize, dst_idx: usize, len: usize, k: usize)
    req is_zst == (std::mem::size_of::<T>() == 0) &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        (if is_zst { cap == usize::MAX } else { cap <= isize::MAX }) &*&
        (if cap == 0 { head == 0 } else { 0 <= head &*& head < cap }) &*&
        0 <= len0 &*& 0 <= len &*& len0 + len <= cap &*&
        dst_idx == wrap_idx(wrapping_add_usize(head, len0), cap) &*&
        cap - dst_idx >= len &*&
        0 <= k &*& k <= len &*&
        WriteIterNoWrapCtx::<T>(is_zst, lft, t, ptr, cap, head, len0, dst_idx, len) &*&
        array_at_lft::<T>(lft, ptr + dst_idx, k, ?es) &*& foreach(es, own::<T>(t)) &*&
        array_at_lft_::<T>(lft, ptr + dst_idx + k, len - k, _);
    ens RingBuf::<T>(lft, t, ptr, cap, head, len0 + k);
{
    open WriteIterNoWrapCtx::<T>(is_zst, lft, t, ptr, cap, head, len0, dst_idx, len);
    if is_zst {
        leak array_at_lft_::<T>(lft, ptr + dst_idx + k, len - k, _);
        ZST_RingBuf_append::<T>(lft, t, ptr, cap, head, len0, k);
    } else if head + len0 == cap {
        open ParkedArrayAtLft_::<T>(lft, ptr + len, head - len);
        ptr_add_assoc::<T>(ptr, k, len - k);
        array_at_lft__join::<T>(ptr + k);
        if k == 0 {
            open array_at_lft::<T>(lft, ptr, 0, es);
            open foreach(es, own::<T>(t));
            ptr_add_assoc::<T>(ptr, head, len0);
            close array_at_lft_::<T>(lft, ptr + head + len0, 0, []);
            close RingBuf::<T>(lft, t, ptr, cap, head, len0);
        } else {
            close RingBuf::<T>(lft, t, ptr, cap, head, len0 + k);
        }
    } else if head + len0 < cap {
        open ParkedArrayAtLft_::<T>(lft, ptr, head);
        open ParkedArrayAtLft_::<T>(lft, ptr + (dst_idx + len), cap - dst_idx - len);
        assert array_at_lft::<T>(lft, ptr + head, len0, ?vs0);
        ptr_add_assoc::<T>(ptr, head, len0);
        array_at_lft_join_exact::<T>(lft, ptr + head, len0, vs0, k, es);
        foreach_append(vs0, es);
        ptr_add_assoc::<T>(ptr, dst_idx, k);
        ptr_add_assoc::<T>(ptr + dst_idx, k, len - k);
        ptr_add_assoc::<T>(ptr, dst_idx, len);
        array_at_lft__join::<T>(ptr + dst_idx + k);
        ptr_add_assoc::<T>(ptr, head, len0 + k);
        close RingBuf::<T>(lft, t, ptr, cap, head, len0 + k);
    } else {
        open ParkedArrayAtLft_::<T>(lft, ptr + (dst_idx + len), cap - len0 - len);
        assert array_at_lft::<T>(lft, ptr, dst_idx, ?back0);
        array_at_lft_join_exact::<T>(lft, ptr, dst_idx, back0, k, es);
        foreach_append(back0, es);
        ptr_add_assoc::<T>(ptr, dst_idx, k);
        ptr_add_assoc::<T>(ptr + dst_idx, k, len - k);
        ptr_add_assoc::<T>(ptr, dst_idx, len);
        array_at_lft__join::<T>(ptr + dst_idx + k);
        close RingBuf::<T>(lft, t, ptr, cap, head, len0 + k);
    }
}

pred WriteIterWrapS1<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len0: usize, dst_idx: usize, len: usize) =
    if is_zst {
        RingBuf::<T>(lft, t, ptr, cap, head, len0)
    } else {
        ParkedArrayAtLft_::<T>(lft, ptr, head) &*&
        array_at_lft::<T>(lft, ptr + head, len0, ?vs0) &*& foreach(vs0, own::<T>(t))
    };

pred WriteIterWrapS2<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len0: usize, dst_idx: usize, len: usize, k1: usize) =
    if is_zst {
        RingBuf::<T>(lft, t, ptr, cap, head, len0 + k1)
    } else if k1 == cap - dst_idx {
        array_at_lft::<T>(lft, ptr + head, cap - head, ?front) &*& foreach(front, own::<T>(t)) &*&
        ParkedArrayAtLft_::<T>(lft, ptr + (len - (cap - dst_idx)), head - (len - (cap - dst_idx)))
    } else {
        ParkedArrayAtLft_::<T>(lft, ptr, head) &*&
        array_at_lft::<T>(lft, ptr + head, len0 + k1, ?vs1) &*& foreach(vs1, own::<T>(t)) &*&
        ParkedArrayAtLft_::<T>(lft, ptr + (dst_idx + k1), (cap - dst_idx) - k1)
    };

lem write_iter_wrap_prep<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len0: usize, dst_idx: usize, len: usize)
    req is_zst == (std::mem::size_of::<T>() == 0) &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        (if is_zst { cap == usize::MAX } else { cap <= isize::MAX }) &*&
        RingBuf::<T>(lft, t, ptr, cap, head, len0) &*&
        0 <= len &*& len0 + len <= cap &*&
        dst_idx == wrap_idx(wrapping_add_usize(head, len0), cap) &*&
        cap - dst_idx < len;
    ens array_at_lft_::<T>(lft, ptr + dst_idx, cap - dst_idx, _) &*&
        WriteIterWrapS1::<T>(is_zst, lft, t, ptr, cap, head, len0, dst_idx, len);
{
    if is_zst {
        RingBuf_ptr_limits::<T>(lft, t, ptr, cap, head, len0);
        close array_at_lft_::<u8>(lft, ptr as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_::<T>(ptr + dst_idx, cap - dst_idx);
        close WriteIterWrapS1::<T>(true, lft, t, ptr, cap, head, len0, dst_idx, len);
    } else {
        open RingBuf::<T>(lft, t, ptr, cap, head, len0);
        ptr_add_assoc::<T>(ptr, head, len0);
        close ParkedArrayAtLft_::<T>(lft, ptr, head);
        close WriteIterWrapS1::<T>(false, lft, t, ptr, cap, head, len0, dst_idx, len);
    }
}

lem write_iter_wrap_mid<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len0: usize, dst_idx: usize, len: usize, k1: usize)
    req is_zst == (std::mem::size_of::<T>() == 0) &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        (if is_zst { cap == usize::MAX } else { cap <= isize::MAX }) &*&
        (if cap == 0 { head == 0 } else { 0 <= head &*& head < cap }) &*&
        0 <= len0 &*& 0 <= len &*& len0 + len <= cap &*&
        dst_idx == wrap_idx(wrapping_add_usize(head, len0), cap) &*&
        cap - dst_idx < len &*&
        0 <= k1 &*& k1 <= cap - dst_idx &*&
        WriteIterWrapS1::<T>(is_zst, lft, t, ptr, cap, head, len0, dst_idx, len) &*&
        array_at_lft::<T>(lft, ptr + dst_idx, k1, ?es1) &*& foreach(es1, own::<T>(t)) &*&
        array_at_lft_::<T>(lft, ptr + dst_idx + k1, (cap - dst_idx) - k1, _);
    ens array_at_lft_::<T>(lft, ptr + 0, if k1 == cap - dst_idx { len - (cap - dst_idx) } else { 0 }, _) &*&
        WriteIterWrapS2::<T>(is_zst, lft, t, ptr, cap, head, len0, dst_idx, len, k1);
{
    let hr = cap - dst_idx;
    let rem = if k1 == hr { len - hr } else { 0 };
    open WriteIterWrapS1::<T>(is_zst, lft, t, ptr, cap, head, len0, dst_idx, len);
    if is_zst {
        leak array_at_lft_::<T>(lft, ptr + dst_idx + k1, hr - k1, _);
        ZST_RingBuf_append::<T>(lft, t, ptr, cap, head, len0, k1);
        RingBuf_ptr_limits::<T>(lft, t, ptr, cap, head, len0 + k1);
        close array_at_lft_::<u8>(lft, ptr as *u8, 0, []);
        u8s_at_lft__to_array_at_lft_::<T>(ptr + 0, rem);
        close WriteIterWrapS2::<T>(true, lft, t, ptr, cap, head, len0, dst_idx, len, k1);
    } else {
        assert array_at_lft::<T>(lft, ptr + head, len0, ?vs0);
        ptr_add_assoc::<T>(ptr, head, len0);
        array_at_lft_join_exact::<T>(lft, ptr + head, len0, vs0, k1, es1);
        foreach_append(vs0, es1);
        if k1 == hr {
            open array_at_lft_::<T>(lft, ptr + dst_idx + k1, 0, _);
            open ParkedArrayAtLft_::<T>(lft, ptr, head);
            array_at_lft__split::<T>(ptr, len - hr);
            close ParkedArrayAtLft_::<T>(lft, ptr + (len - hr), head - (len - hr));
            close WriteIterWrapS2::<T>(false, lft, t, ptr, cap, head, len0, dst_idx, len, k1);
        } else {
            ptr_add_assoc::<T>(ptr, dst_idx, k1);
            close ParkedArrayAtLft_::<T>(lft, ptr + (dst_idx + k1), hr - k1);
            ParkedArrayAtLft__limits::<T>(lft, ptr, head);
            close array_at_lft_::<T>(lft, ptr + 0, 0, []);
            close WriteIterWrapS2::<T>(false, lft, t, ptr, cap, head, len0, dst_idx, len, k1);
        }
    }
}

lem write_iter_wrap_finish<T>(is_zst: bool, lft: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len0: usize, dst_idx: usize, len: usize, k1: usize, k2: usize)
    req is_zst == (std::mem::size_of::<T>() == 0) &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        (if is_zst { cap == usize::MAX } else { cap <= isize::MAX }) &*&
        (if cap == 0 { head == 0 } else { 0 <= head &*& head < cap }) &*&
        0 <= len0 &*& 0 <= len &*& len0 + len <= cap &*&
        dst_idx == wrap_idx(wrapping_add_usize(head, len0), cap) &*&
        cap - dst_idx < len &*&
        0 <= k1 &*& k1 <= cap - dst_idx &*&
        0 <= k2 &*& k2 <= (if k1 == cap - dst_idx { len - (cap - dst_idx) } else { 0 }) &*&
        WriteIterWrapS2::<T>(is_zst, lft, t, ptr, cap, head, len0, dst_idx, len, k1) &*&
        array_at_lft::<T>(lft, ptr + 0, k2, ?es2) &*& foreach(es2, own::<T>(t)) &*&
        array_at_lft_::<T>(lft, ptr + 0 + k2, (if k1 == cap - dst_idx { len - (cap - dst_idx) } else { 0 }) - k2, _);
    ens RingBuf::<T>(lft, t, ptr, cap, head, len0 + k1 + k2);
{
    let hr = cap - dst_idx;
    let rem = if k1 == hr { len - hr } else { 0 };
    open WriteIterWrapS2::<T>(is_zst, lft, t, ptr, cap, head, len0, dst_idx, len, k1);
    if is_zst {
        leak array_at_lft_::<T>(lft, ptr + 0 + k2, rem - k2, _);
        ZST_RingBuf_append::<T>(lft, t, ptr, cap, head, len0 + k1, k2);
    } else if k1 == hr {
        open ParkedArrayAtLft_::<T>(lft, ptr + (len - hr), head - (len - hr));
        ptr_add_assoc::<T>(ptr, k2, rem - k2);
        array_at_lft__join::<T>(ptr + k2);
        if k2 == 0 {
            open array_at_lft::<T>(lft, ptr, 0, es2);
            open foreach(es2, own::<T>(t));
            ptr_add_assoc::<T>(ptr, head, len0 + k1);
            close array_at_lft_::<T>(lft, ptr + head + (len0 + k1), 0, []);
            close RingBuf::<T>(lft, t, ptr, cap, head, len0 + k1);
        } else {
            close RingBuf::<T>(lft, t, ptr, cap, head, len0 + k1 + k2);
        }
    } else {
        open array_at_lft::<T>(lft, ptr, 0, es2);
        open foreach(es2, own::<T>(t));
        open array_at_lft_::<T>(lft, ptr, 0, _);
        open ParkedArrayAtLft_::<T>(lft, ptr, head);
        open ParkedArrayAtLft_::<T>(lft, ptr + (dst_idx + k1), hr - k1);
        ptr_add_assoc::<T>(ptr, head, len0 + k1);
        close RingBuf::<T>(lft, t, ptr, cap, head, len0 + k1);
    }
}

@*/

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Clone, A: Allocator + Clone> Clone for VecDeque<T, A> {
    fn clone(&self) -> Self {
        let mut deq = Self::with_capacity_in(self.len(), self.allocator().clone());
        deq.extend(self.iter().cloned());
        deq
    }

    /// Overwrites the contents of `self` with a clone of the contents of `source`.
    ///
    /// This method is preferred over simply assigning `source.clone()` to `self`,
    /// as it avoids reallocation if possible.
    fn clone_from(&mut self, source: &Self) {
        self.clear();
        self.extend(source.iter().cloned());
    }
}

/// Runs the destructor for all items in the slice when it gets dropped (normally or
/// during unwinding).
struct Dropper<'a, T>(&'a mut [T]);

impl<T> Drop for Dropper<'_, T> {
    fn drop(&mut self) {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            ptr::drop_in_place(self.0);
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<#[may_dangle] T, A: Allocator> Drop for VecDeque<T, A> {
    fn drop(&mut self) {
        let (front, back) = self.as_mut_slices();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let _back_dropper = Dropper(back);
            // use drop for [T]
            ptr::drop_in_place(front);
        }
        // RawVec handles deallocation
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> Default for VecDeque<T> {
    /// Creates an empty deque.
    #[inline]
    fn default() -> VecDeque<T> {
        VecDeque::new()
    }
}

impl<T, A: Allocator> VecDeque<T, A> {
    /// Marginally more convenient
    #[inline]
    fn ptr(&self) -> *mut T
    //@ req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == ptr;
    /*@
    safety_proof {
        open <VecDeque<T, A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
        //@ let buf_ref = precreate_ref(&(*self).buf);
        //@ raw_vec::init_ref_RawVec_(buf_ref);
        //@ open_frac_borrow(k, ref_initialized_(buf_ref), q/2);
        //@ open [?f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        let r = self.buf.ptr();
        //@ close [f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        //@ close_frac_borrow(f, ref_initialized_(buf_ref));
        r
    }

    /// Appends an element to the buffer.
    ///
    /// # Safety
    ///
    /// May only be called if `deque.len() < deque.capacity()`
    #[inline]
    unsafe fn push_unchecked(&mut self, element: T)
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*& VecDeque_raw(t, self0, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*&
        RingBuf::<T>(alloc_id.lft, t, ptr, cap, head, len) &*&
        <T>.own(t, element) &*&
        len < cap;
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& VecDeque_raw(t, self1, alloc_id, ptr, cap, head, len + 1) &*&
        RingBuf::<T>(alloc_id.lft, t, ptr, cap, head, len + 1);
    @*/
    {
        //@ VecDeque_raw_inv2();
        // SAFETY: Because of the precondition, it's guaranteed that there is space
        // in the logical array after the last element.
        unsafe {
            self.buffer_write(
                {
                    //@ let k = begin_lifetime();
                    //@ share_VecDeque(k, self);
                    //@ let self_ref = precreate_ref(self);
                    //@ init_ref_VecDeque_(self_ref);
                    //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
                    //@ open [?f]ref_initialized_::<VecDeque<T, A>>(self_ref)();
                    let idx = self.to_wrapped_index({
                        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
                        //@ open_frac_borrow(k, VecDeque_frac_borrow_content(self, head, len), 1/2);
                        //@ open [?fl]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
                        let cur_len = self.len;
                        //@ close [fl]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
                        //@ close_frac_borrow(fl, VecDeque_frac_borrow_content(self, head, len));
                        cur_len
                    });
                    //@ close [f]ref_initialized_::<VecDeque<T, A>>(self_ref)();
                    //@ close_frac_borrow(f, ref_initialized_(self_ref));
                    //@ end_lifetime(k);
                    //@ end_share_VecDeque(self);
                    //@ RingBuf_extract_back_slot::<T>(alloc_id.lft, t, ptr, cap, head, len, idx.0);
                    idx
                },
                element,
            )
        };
        //@ assert *self |-> ?self_bw;
        //@ open VecDeque_raw(t, self_bw, alloc_id, ptr, cap, head, len);
        //@ open_points_to(self);
        // This can't overflow because `deque.len() < deque.capacity() <= usize::MAX`.
        self.len += 1;
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        //@ close VecDeque_raw(t, self1, alloc_id, ptr, cap, head, len + 1);
        //@ RingBuf_insert_back_slot::<T>(alloc_id.lft, t, ptr, cap, head, len, wrap_idx(wrapping_add_usize(head, len), cap), element);
    }

    /// Prepends an element to the buffer.
    ///
    /// # Safety
    ///
    /// May only be called if `deque.len() < deque.capacity()`
    #[inline]
    unsafe fn push_front_unchecked(&mut self, element: T)
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*& VecDeque_raw(t, self0, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*&
        RingBuf::<T>(alloc_id.lft, t, ptr, cap, head, len) &*&
        <T>.own(t, element) &*&
        len < cap;
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& VecDeque_raw(t, self1, alloc_id, ptr, cap, ?new_head, len + 1) &*&
        RingBuf::<T>(alloc_id.lft, t, ptr, cap, new_head, len + 1);
    @*/
    {
        //@ VecDeque_raw_inv2();
        self.head = {
            //@ let k = begin_lifetime();
            //@ share_VecDeque(k, self);
            //@ let self_ref = precreate_ref(self);
            //@ init_ref_VecDeque_(self_ref);
            //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
            //@ open [?f]ref_initialized_::<VecDeque<T, A>>(self_ref)();
            let new_head = self.wrap_sub(
                {
                    //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
                    //@ open_frac_borrow(k, VecDeque_frac_borrow_content(self, head, len), 1/2);
                    //@ open [?fh]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
                    let cur_head = self.head;
                    //@ close [fh]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
                    //@ close_frac_borrow(fh, VecDeque_frac_borrow_content(self, head, len));
                    cur_head
                },
                1,
            );
            //@ close [f]ref_initialized_::<VecDeque<T, A>>(self_ref)();
            //@ close_frac_borrow(f, ref_initialized_(self_ref));
            //@ end_lifetime(k);
            //@ end_share_VecDeque(self);
            //@ assert *self |-> ?self_h0;
            //@ open VecDeque_raw(t, self_h0, alloc_id, ptr, cap, head, len);
            //@ open_points_to(self);
            new_head
        };
        //@ close_points_to(self);
        //@ assert *self |-> ?self_h1;
        //@ let nh = wrap_idx(wrapping_add_usize(std::num::wrapping_sub_usize(head, 1), cap), cap);
        //@ close VecDeque_raw(t, self_h1, alloc_id, ptr, cap, nh, len);
        //@ RingBuf_extract_front_slot::<T>(alloc_id.lft, t, ptr, cap, head, nh, len);
        // SAFETY: Because of the precondition, it's guaranteed that there is space
        // in the logical array before the first element (where self.head is now).
        unsafe {
            self.buffer_write(
                {
                    //@ open_points_to(self);
                    let h = self.head;
                    //@ close_points_to(self);
                    h
                },
                element,
            )
        };
        //@ assert *self |-> ?self_bw;
        //@ open VecDeque_raw(t, self_bw, alloc_id, ptr, cap, nh, len);
        //@ open_points_to(self);
        // This can't overflow because `deque.len() < deque.capacity() <= usize::MAX`.
        self.len += 1;
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        //@ close VecDeque_raw(t, self1, alloc_id, ptr, cap, nh, len + 1);
        //@ RingBuf_insert_front_slot::<T>(alloc_id.lft, t, ptr, cap, head, nh, len, element);
    }

    /// Moves an element out of the buffer
    #[inline]
    unsafe fn buffer_read(&mut self, off: WrappedIndex) -> T
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*& VecDeque_raw(t, self0, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*&
        0 <= off.0 &*& off.0 < cap &*&
        points_to_at_lft(alloc_id.lft, ptr + off.0, ?v);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& VecDeque_raw(t, self1, alloc_id, ptr, cap, head, len) &*&
        points_to_at_lft_(alloc_id.lft, ptr + off.0, _) &*&
        result == v;
    @*/
    {
        //@ assert lifetime_token(?flft);
        //@ VecDeque_raw_inv2();
        //@ open VecDeque_raw(t, self0, alloc_id, ptr, cap, head, len);
        //@ RawVec_offset_valid::<T, A>(off.0);
        //@ close VecDeque_raw(t, self0, alloc_id, ptr, cap, head, len);
        //@ let k = begin_lifetime();
        //@ share_VecDeque(k, self);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_VecDeque_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [?f]ref_initialized_::<VecDeque<T, A>>(self_ref)();
        let p = self.ptr();
        //@ close [f]ref_initialized_::<VecDeque<T, A>>(self_ref)();
        //@ close_frac_borrow(f, ref_initialized_(self_ref));
        //@ end_lifetime(k);
        //@ end_share_VecDeque(self);
        //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_lft = lifetime_token_trade(flft, 1/2, alloc_id.lft);
        //@ open_points_to_at_lft(ptr + off.0, q_lft);
        //@ points_to_limits(ptr + off.0);
        // SAFETY: Upheld by caller.
        let r = unsafe { ptr::read(p.add(off.as_index())) };
        //@ close_points_to_at_lft_(ptr + off.0);
        //@ lifetime_token_trade_back(q_lft, alloc_id.lft);
        r
    }

    /// Writes an element into the buffer, moving it and returning a pointer to it.
    /// # Safety
    ///
    /// May only be called if `off < self.capacity()`.
    #[inline]
    unsafe fn buffer_write(&mut self, off: WrappedIndex, value: T) -> &mut T
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*& VecDeque_raw(t, self0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len) &*&
        0 <= off.0 &*& off.0 < cap &*&
        points_to_at_lft_(alloc_id.lft, buf_ptr + off.0, _);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& VecDeque_raw(t, self1, alloc_id, buf_ptr, cap, head, len) &*&
        points_to_at_lft(alloc_id.lft, buf_ptr + off.0, value) &*&
        result == buf_ptr + off.0;
    @*/
    {
        //@ assert lifetime_token(?flft);
        //@ VecDeque_raw_inv2();
        //@ open VecDeque_raw(t, self0, alloc_id, buf_ptr, cap, head, len);
        //@ RawVec_offset_valid::<T, A>(off.0);
        //@ close VecDeque_raw(t, self0, alloc_id, buf_ptr, cap, head, len);
        //@ let k = begin_lifetime();
        //@ share_VecDeque(k, self);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_VecDeque_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [?f]ref_initialized_::<VecDeque<T, A>>(self_ref)();
        let p = self.ptr();
        //@ close [f]ref_initialized_::<VecDeque<T, A>>(self_ref)();
        //@ close_frac_borrow(f, ref_initialized_(self_ref));
        //@ end_lifetime(k);
        //@ end_share_VecDeque(self);
        //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_lft = lifetime_token_trade(flft, 1/2, alloc_id.lft);
        //@ open_points_to_at_lft_(buf_ptr + off.0, q_lft);
        //@ points_to__limits(buf_ptr + off.0);
        // SAFETY: Upheld by caller.
        unsafe {
            let ptr = p.add(off.as_index());
            ptr::write(ptr, value);
            //@ close_points_to_at_lft(ptr);
            //@ lifetime_token_trade_back(q_lft, alloc_id.lft);
            &mut *ptr
        }
    }

    /// Returns a slice pointer into the buffer.
    /// `range` must lie inside `0..self.capacity()`.
    #[inline]
    unsafe fn buffer_range(&self, range: Range<usize>) -> *mut [T]
    /*@
    req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k) &*&
        0 <= range.start &*& range.start <= range.end &*& range.end <= cap &*&
        range.start * std::mem::size_of::<T>() <= isize::MAX &*&
        pointer_within_limits(ptr + range.start) == true;
    @*/
    /*@
    ens [q]lifetime_token(k) &*&
        result as *T == ptr + range.start &*& result.len() == range.end - range.start;
    @*/
    {
        //@ VecDeque_share__inv();
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_VecDeque_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), q/2);
        //@ open [?fp]ref_initialized_::<VecDeque<T, A>>(self_ref)();
        // SAFETY: Upheld by caller.
        let p = unsafe { &*(self as *const VecDeque<T, A>) }.ptr();
        //@ close [fp]ref_initialized_::<VecDeque<T, A>>(self_ref)();
        //@ close_frac_borrow(fp, ref_initialized_(self_ref));
        unsafe { p.add(range.start).cast_slice(range.end - range.start) }
    }

    /// Returns `true` if the buffer is at full capacity.
    #[inline]
    fn is_full(&self) -> bool
    //@ req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == (len == cap);
    /*@
    safety_proof {
        open <VecDeque<T, A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
        //@ open_frac_borrow(k, VecDeque_frac_borrow_content(self, head, len), q/2);
        //@ open [?fl]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        let l = self.len;
        //@ close [fl]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ close_frac_borrow(fl, VecDeque_frac_borrow_content(self, head, len));
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_VecDeque_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), q/2);
        //@ open [?fc]ref_initialized_::<VecDeque<T, A>>(self_ref)();
        let c = unsafe { &*(self as *const VecDeque<T, A>) }.capacity();
        //@ close [fc]ref_initialized_::<VecDeque<T, A>>(self_ref)();
        //@ close_frac_borrow(fc, ref_initialized_(self_ref));
        l == c
    }

    /// Returns the index in the underlying buffer for a given logical element
    /// index + addend.
    #[inline]
    fn wrap_add(&self, idx: WrappedIndex, addend: usize) -> WrappedIndex
    /*@
    req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k) &*&
        0 <= idx.0 &*& idx.0 <= usize::MAX;
    @*/
    /*@
    ens [q]lifetime_token(k) &*&
        result.0 == wrap_idx(wrapping_add_usize(idx.0, addend), cap) &*&
        0 <= result.0 &*& result.0 <= usize::MAX;
    @*/
    /*@
    safety_proof {
        open <VecDeque<T, A>>.share(?k, _t, self);
        open_WrappedIndex_own(_t, idx);
        let r = call();
        close_WrappedIndex_own(_t, r);
    }
    @*/
    {
        //@ VecDeque_share__inv();
        let s = usize_wrapping_add__VeriFast_wrapper(idx.as_index(), addend);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_VecDeque_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), q/2);
        //@ open [?fc]ref_initialized_::<VecDeque<T, A>>(self_ref)();
        let c = unsafe { &*(self as *const VecDeque<T, A>) }.capacity();
        //@ close [fc]ref_initialized_::<VecDeque<T, A>>(self_ref)();
        //@ close_frac_borrow(fc, ref_initialized_(self_ref));
        wrap_index(s, c)
    }

    #[inline]
    fn to_wrapped_index(&self, idx: usize) -> WrappedIndex
    /*@
    req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    @*/
    /*@
    ens [q]lifetime_token(k) &*&
        result.0 == wrap_idx(wrapping_add_usize(head, idx), cap) &*&
        0 <= result.0 &*& result.0 <= usize::MAX;
    @*/
    /*@
    safety_proof {
        open <VecDeque<T, A>>.share(?k, _t, self);
        let r = call();
        close_WrappedIndex_own(_t, r);
    }
    @*/
    {
        //@ VecDeque_share__inv();
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_VecDeque_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), q/2);
        //@ open [?fc]ref_initialized_::<VecDeque<T, A>>(self_ref)();
        let r = unsafe { &*(self as *const VecDeque<T, A>) }.wrap_add(
            {
                //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
                //@ open_frac_borrow(k, VecDeque_frac_borrow_content(self, head, len), q/2);
                //@ open [?fh]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
                let h = self.head;
                //@ close [fh]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
                //@ close_frac_borrow(fh, VecDeque_frac_borrow_content(self, head, len));
                h
            },
            idx,
        );
        //@ close [fc]ref_initialized_::<VecDeque<T, A>>(self_ref)();
        //@ close_frac_borrow(fc, ref_initialized_(self_ref));
        r
    }

    /// Returns the index in the underlying buffer for a given logical element
    /// index - subtrahend.
    #[inline]
    fn wrap_sub(&self, idx: WrappedIndex, subtrahend: usize) -> WrappedIndex
    /*@
    req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k) &*&
        0 <= idx.0 &*& idx.0 <= usize::MAX;
    @*/
    /*@
    ens [q]lifetime_token(k) &*&
        result.0 == wrap_idx(wrapping_add_usize(std::num::wrapping_sub_usize(idx.0, subtrahend), cap), cap) &*&
        0 <= result.0 &*& result.0 <= usize::MAX;
    @*/
    /*@
    safety_proof {
        open <VecDeque<T, A>>.share(?k, _t, self);
        open_WrappedIndex_own(_t, idx);
        let r = call();
        close_WrappedIndex_own(_t, r);
    }
    @*/
    {
        //@ VecDeque_share__inv();
        let s0 = idx.as_index().wrapping_sub(subtrahend);
        //@ let self_ref1 = precreate_ref(self);
        //@ init_ref_VecDeque_(self_ref1);
        //@ open_frac_borrow(k, ref_initialized_(self_ref1), q/2);
        //@ open [?fc1]ref_initialized_::<VecDeque<T, A>>(self_ref1)();
        let c1 = unsafe { &*(self as *const VecDeque<T, A>) }.capacity();
        //@ close [fc1]ref_initialized_::<VecDeque<T, A>>(self_ref1)();
        //@ close_frac_borrow(fc1, ref_initialized_(self_ref1));
        let s1 = usize_wrapping_add__VeriFast_wrapper(s0, c1);
        //@ let self_ref2 = precreate_ref(self);
        //@ init_ref_VecDeque_(self_ref2);
        //@ open_frac_borrow(k, ref_initialized_(self_ref2), q/2);
        //@ open [?fc2]ref_initialized_::<VecDeque<T, A>>(self_ref2)();
        let c2 = unsafe { &*(self as *const VecDeque<T, A>) }.capacity();
        //@ close [fc2]ref_initialized_::<VecDeque<T, A>>(self_ref2)();
        //@ close_frac_borrow(fc2, ref_initialized_(self_ref2));
        wrap_index(s1, c2)
    }

    /// Get source, destination and count (like the arguments to [`ptr::copy_nonoverlapping`])
    /// for copying `count` values from index `src` to index `dst`.
    /// One of the ranges can wrap around the physical buffer, for this reason 2 triples are returned.
    ///
    /// Use of the word "ranges" specifically refers to `src..src + count` and `dst..dst + count`.
    ///
    /// # Safety
    ///
    /// - Ranges must not overlap: `src.abs_diff(dst) >= count`.
    /// - Ranges must be in bounds of the logical buffer: `src + count <= self.capacity()` and `dst + count <= self.capacity()`.
    /// - `head` must be in bounds: `head < self.capacity()`, unless `self.capacity() == 0`, in which case `head == 0`.
    #[cfg(not(no_global_oom_handling))]
    unsafe fn nonoverlapping_ranges(
        &mut self,
        src: usize,
        dst: usize,
        count: usize,
        head: WrappedIndex,
    ) -> [(*const T, *mut T, usize); 2] {
        // "`src` and `dst` must be at least as far apart as `count`"
        debug_assert!(
            src.abs_diff(dst) >= count,
            "`src` and `dst` must not overlap. src={src} dst={dst} count={count}",
        );
        debug_assert!(
            src.max(dst) + count <= self.capacity(),
            "ranges must be in bounds. src={src} dst={dst} count={count} cap={}",
            self.capacity(),
        );

        let wrapped_src = self.wrap_add(head, src);
        let wrapped_dst = self.wrap_add(head, dst);

        let room_after_src = self.capacity() - wrapped_src.as_index();
        let room_after_dst = self.capacity() - wrapped_dst.as_index();

        let src_wraps = room_after_src < count;
        let dst_wraps = room_after_dst < count;

        // Wrapping occurs if `capacity` is contained within `wrapped_src..wrapped_src + count` or `wrapped_dst..wrapped_dst + count`.
        // Since these two ranges must not overlap as per the safety invariants of this function, only one range can wrap.
        debug_assert!(
            !(src_wraps && dst_wraps),
            "BUG: at most one of src and dst can wrap. src={src} dst={dst} count={count} cap={}",
            self.capacity(),
        );

        // ignore-tidy-undocumented-unsafe
        unsafe {
            let ptr = self.ptr();
            let src_ptr = ptr.add(wrapped_src.as_index());
            let dst_ptr = ptr.add(wrapped_dst.as_index());

            if src_wraps {
                [
                    (src_ptr, dst_ptr, room_after_src),
                    (ptr, dst_ptr.add(room_after_src), count - room_after_src),
                ]
            } else if dst_wraps {
                [
                    (src_ptr, dst_ptr, room_after_dst),
                    (src_ptr.add(room_after_dst), ptr, count - room_after_dst),
                ]
            } else {
                [
                    (src_ptr, dst_ptr, count),
                    // null pointers are fine as long as the count is 0
                    (ptr::null(), ptr::null_mut(), 0),
                ]
            }
        }
    }

    /// Copies a contiguous block of memory len long from src to dst
    #[inline]
    unsafe fn copy(&mut self, src: WrappedIndex, dst: WrappedIndex, len: usize)
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*& VecDeque_raw(t, self0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len0) &*&
        0 <= src.0 &*& 0 <= dst.0 &*& src.0 + len <= cap &*& dst.0 + len <= cap &*&
        CopySrcDst_::<T>(alloc_id.lft, buf_ptr, src.0, dst.0, len, ?vs);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& VecDeque_raw(t, self1, alloc_id, buf_ptr, cap, head, len0) &*&
        CopyResult_::<T>(alloc_id.lft, buf_ptr, src.0, dst.0, len, vs);
    @*/
    {
        //@ assert lifetime_token(?flft);
        //@ VecDeque_raw_inv2();
        if cfg!(debug_assertions) { //~allow_dead_code
            let dst_end = unsafe { wrapped_index_add_usize__VeriFast_wrapper(dst, len) };
            //@ let k_d1 = begin_lifetime();
            //@ share_VecDeque(k_d1, self);
            //@ let self_ref_d1 = precreate_ref(self);
            //@ init_ref_VecDeque_(self_ref_d1);
            //@ open_frac_borrow(k_d1, ref_initialized_(self_ref_d1), 1/2);
            //@ open [?fd1]ref_initialized_::<VecDeque<T, A>>(self_ref_d1)();
            let cap_d1 = self.capacity();
            //@ close [fd1]ref_initialized_::<VecDeque<T, A>>(self_ref_d1)();
            //@ close_frac_borrow(fd1, ref_initialized_(self_ref_d1));
            //@ end_lifetime(k_d1);
            //@ end_share_VecDeque(self);
            if !(dst_end <= cap_d1) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        if cfg!(debug_assertions) { //~allow_dead_code
            let src_end = unsafe { wrapped_index_add_usize__VeriFast_wrapper(src, len) };
            //@ let k_d2 = begin_lifetime();
            //@ share_VecDeque(k_d2, self);
            //@ let self_ref_d2 = precreate_ref(self);
            //@ init_ref_VecDeque_(self_ref_d2);
            //@ open_frac_borrow(k_d2, ref_initialized_(self_ref_d2), 1/2);
            //@ open [?fd2]ref_initialized_::<VecDeque<T, A>>(self_ref_d2)();
            let cap_d2 = self.capacity();
            //@ close [fd2]ref_initialized_::<VecDeque<T, A>>(self_ref_d2)();
            //@ close_frac_borrow(fd2, ref_initialized_(self_ref_d2));
            //@ end_lifetime(k_d2);
            //@ end_share_VecDeque(self);
            if !(src_end <= cap_d2) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        //@ assert *self |-> ?self_p0;
        //@ open VecDeque_raw(t, self_p0, alloc_id, buf_ptr, cap, head, len0);
        //@ RawVec_offset_valid::<T, A>(src.0);
        //@ RawVec_offset_valid::<T, A>(dst.0);
        //@ close VecDeque_raw(t, self_p0, alloc_id, buf_ptr, cap, head, len0);
        //@ let k_p1 = begin_lifetime();
        //@ share_VecDeque(k_p1, self);
        //@ let self_ref_p1 = precreate_ref(self);
        //@ init_ref_VecDeque_(self_ref_p1);
        //@ open_frac_borrow(k_p1, ref_initialized_(self_ref_p1), 1/2);
        //@ open [?fp1]ref_initialized_::<VecDeque<T, A>>(self_ref_p1)();
        let p1 = self.ptr();
        //@ close [fp1]ref_initialized_::<VecDeque<T, A>>(self_ref_p1)();
        //@ close_frac_borrow(fp1, ref_initialized_(self_ref_p1));
        //@ end_lifetime(k_p1);
        //@ end_share_VecDeque(self);
        // SAFETY: Upheld by caller.
        unsafe {
            //@ open CopySrcDst_::<T>(alloc_id.lft, buf_ptr, src.0, dst.0, len, vs);
            /*@
            {
                if src.0 < dst.0 && dst.0 < src.0 + len {
                    std::alloc::Layout_inv(Layout::new::<T>());
                    let d0 = dst.0 - src.0;
                    ptr_add_assoc::<T>(buf_ptr, src.0, d0);
                    ptr_add_assoc::<T>(buf_ptr, src.0, len);
                    mul_mono_l(0, d0, std::mem::size_of::<T>());
                    mul_mono_l(d0, len, std::mem::size_of::<T>());
                } else if src.0 != dst.0 && (src.0 + len <= dst.0 || dst.0 + len <= src.0) {
                    ParkedArrayAtLft__limits::<T>(alloc_id.lft, buf_ptr + dst.0, len);
                } else if dst.0 < src.0 && src.0 < dst.0 + len {
                    ParkedArrayAtLft__limits::<T>(alloc_id.lft, buf_ptr + dst.0, src.0 - dst.0);
                }
            }
            @*/
            let src_p: *const T = p1.add(src.as_index());
            //@ let k_p2 = begin_lifetime();
            //@ share_VecDeque(k_p2, self);
            //@ let self_ref_p2 = precreate_ref(self);
            //@ init_ref_VecDeque_(self_ref_p2);
            //@ open_frac_borrow(k_p2, ref_initialized_(self_ref_p2), 1/2);
            //@ open [?fp2]ref_initialized_::<VecDeque<T, A>>(self_ref_p2)();
            let p2 = self.ptr();
            //@ close [fp2]ref_initialized_::<VecDeque<T, A>>(self_ref_p2)();
            //@ close_frac_borrow(fp2, ref_initialized_(self_ref_p2));
            //@ end_lifetime(k_p2);
            //@ end_share_VecDeque(self);
            let dst_p = p2.add(dst.as_index());
            //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
            //@ let q_lft = lifetime_token_trade(flft, 1/2, alloc_id.lft);
            /*@
            {
                if std::mem::size_of::<T>() == 0 {
                    close array_::<u8>((buf_ptr + src.0) as *u8, 0, []);
                    close array_::<u8>((buf_ptr + dst.0) as *u8, 0, []);
                    close exists::<option<isize>>(none);
                } else if src.0 == dst.0 {
                    array_at_lft__to_u8s_at_lft_::<T>(buf_ptr + src.0, len);
                    open_array_at_lft_::<u8>((buf_ptr + src.0) as *u8, q_lft);
                    close exists::<option<isize>>(some(0));
                } else if src.0 + len <= dst.0 || dst.0 + len <= src.0 {
                    open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + dst.0, len);
                    array_at_lft__to_u8s_at_lft_::<T>(buf_ptr + src.0, len);
                    array_at_lft__to_u8s_at_lft_::<T>(buf_ptr + dst.0, len);
                    open_array_at_lft_::<u8>((buf_ptr + src.0) as *u8, q_lft / 2);
                    open_array_at_lft_::<u8>((buf_ptr + dst.0) as *u8, q_lft / 2);
                    close exists::<option<isize>>(none);
                } else if src.0 < dst.0 {
                    let d = dst.0 - src.0;
                    let sz = std::mem::size_of::<T>();
                    ptr_add_assoc::<T>(buf_ptr, src.0, len);
                    ptr_add_assoc::<T>(buf_ptr, src.0, d);
                    open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + src.0 + len, d);
                    array_at_lft__to_u8s_at_lft_::<T>(buf_ptr + src.0, len);
                    assert array_at_lft_::<u8>(alloc_id.lft, (buf_ptr + src.0) as *u8, len * sz, ?bs_src);
                    array_at_lft__to_u8s_at_lft_::<T>(buf_ptr + src.0 + len, d);
                    assert array_at_lft_::<u8>(alloc_id.lft, (buf_ptr + src.0 + len) as *u8, d * sz, ?bs_gap);
                    mul_add_l(len, d, sz);
                    array_at_lft__join::<u8>((buf_ptr + src.0) as *u8);
                    open_array_at_lft_::<u8>((buf_ptr + src.0) as *u8, q_lft);
                    array__split::<u8>((buf_ptr + src.0) as *u8, len * sz);
                    take_append(len * sz, bs_src, bs_gap);
                    drop_append(len * sz, bs_src, bs_gap);
                    close exists::<option<isize>>(some(d));
                } else {
                    let d = src.0 - dst.0;
                    let sz = std::mem::size_of::<T>();
                    ptr_add_assoc::<T>(buf_ptr, dst.0, d);
                    ptr_add_assoc::<T>(buf_ptr, dst.0, len);
                    open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + dst.0, d);
                    array_at_lft__to_u8s_at_lft_::<T>(buf_ptr + dst.0, d);
                    assert array_at_lft_::<u8>(alloc_id.lft, (buf_ptr + dst.0) as *u8, d * sz, ?bs_gap);
                    array_at_lft__to_u8s_at_lft_::<T>(buf_ptr + src.0, len);
                    assert array_at_lft_::<u8>(alloc_id.lft, (buf_ptr + src.0) as *u8, len * sz, ?bs_src);
                    mul_add_l(d, len, sz);
                    array_at_lft__join::<u8>((buf_ptr + dst.0) as *u8);
                    open_array_at_lft_::<u8>((buf_ptr + dst.0) as *u8, q_lft);
                    array__split::<u8>((buf_ptr + dst.0) as *u8, d * sz);
                    take_append(d * sz, bs_gap, bs_src);
                    drop_append(d * sz, bs_gap, bs_src);
                    close exists::<option<isize>>(some(-d));
                }
            }
            @*/
            ptr::copy(src_p, dst_p, len);
            /*@
            {
                if std::mem::size_of::<T>() == 0 {
                    open array_::<u8>((buf_ptr + src.0) as *u8, 0, _);
                    open array_::<u8>((buf_ptr + dst.0) as *u8, 0, _);
                } else if src.0 == dst.0 {
                    close_array_at_lft_::<u8>((buf_ptr + src.0) as *u8);
                    u8s_at_lft__to_array_at_lft_::<T>(buf_ptr + dst.0, len);
                } else if src.0 + len <= dst.0 || dst.0 + len <= src.0 {
                    close_array_at_lft_::<u8>((buf_ptr + src.0) as *u8);
                    close_array_at_lft_::<u8>((buf_ptr + dst.0) as *u8);
                    u8s_at_lft__to_array_at_lft_::<T>(buf_ptr + src.0, len);
                    u8s_at_lft__to_array_at_lft_::<T>(buf_ptr + dst.0, len);
                    close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + src.0, len);
                } else if src.0 < dst.0 {
                    let d = dst.0 - src.0;
                    let sz = std::mem::size_of::<T>();
                    assert ((buf_ptr + src.0) as *u8)[..d * sz] |-?-> ?bs_l;
                    assert ((buf_ptr + dst.0) as *u8)[..len * sz] |-?-> ?bs_r;
                    mul_add_l(d, len, sz);
                    array__join::<u8>((buf_ptr + src.0) as *u8);
                    close_array_at_lft_::<u8>((buf_ptr + src.0) as *u8);
                    array_at_lft__split::<u8>((buf_ptr + src.0) as *u8, d * sz);
                    drop_append(d * sz, bs_l, bs_r);
                    ptr_add_aligned::<T>(buf_ptr + src.0, d);
                    u8s_at_lft__to_array_at_lft_::<T>(buf_ptr + src.0, d);
                    u8s_at_lft__to_array_at_lft_::<T>(buf_ptr + dst.0, len);
                    close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + src.0, d);
                } else {
                    let d = src.0 - dst.0;
                    let sz = std::mem::size_of::<T>();
                    assert ((buf_ptr + dst.0) as *u8)[..len * sz] |-?-> ?bs_l;
                    assert ((buf_ptr + dst.0 + len) as *u8)[..d * sz] |-?-> ?bs_r;
                    mul_add_l(len, d, sz);
                    array__join::<u8>((buf_ptr + dst.0) as *u8);
                    close_array_at_lft_::<u8>((buf_ptr + dst.0) as *u8);
                    array_at_lft__split::<u8>((buf_ptr + dst.0) as *u8, len * sz);
                    take_append(len * sz, bs_l, bs_r);
                    ptr_add_aligned::<T>(buf_ptr + dst.0, len);
                    u8s_at_lft__to_array_at_lft_::<T>(buf_ptr + dst.0, len);
                    u8s_at_lft__to_array_at_lft_::<T>(buf_ptr + dst.0 + len, d);
                    close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + dst.0 + len, d);
                }
                lifetime_token_trade_back(q_lft, alloc_id.lft);
                close CopyResult_::<T>(alloc_id.lft, buf_ptr, src.0, dst.0, len, vs);
            }
            @*/
        }
    }

    /// Copies a contiguous block of memory len long from src to dst
    #[inline]
    unsafe fn copy_nonoverlapping(&mut self, src: WrappedIndex, dst: WrappedIndex, len: usize)
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*& VecDeque_raw(t, self0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len0) &*&
        0 <= src.0 &*& 0 <= dst.0 &*& src.0 + len <= cap &*& dst.0 + len <= cap &*&
        array_at_lft::<T>(alloc_id.lft, buf_ptr + src.0, len, ?vs) &*&
        array_at_lft_::<T>(alloc_id.lft, buf_ptr + dst.0, len, _);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& VecDeque_raw(t, self1, alloc_id, buf_ptr, cap, head, len0) &*&
        array_at_lft_::<T>(alloc_id.lft, buf_ptr + src.0, len, _) &*&
        array_at_lft::<T>(alloc_id.lft, buf_ptr + dst.0, len, vs);
    @*/
    {
        //@ assert lifetime_token(?flft);
        //@ VecDeque_raw_inv2();
        if cfg!(debug_assertions) { //~allow_dead_code
            let dst_end = unsafe { wrapped_index_add_usize__VeriFast_wrapper(dst, len) };
            //@ let k_d1 = begin_lifetime();
            //@ share_VecDeque(k_d1, self);
            //@ let self_ref_d1 = precreate_ref(self);
            //@ init_ref_VecDeque_(self_ref_d1);
            //@ open_frac_borrow(k_d1, ref_initialized_(self_ref_d1), 1/2);
            //@ open [?fd1]ref_initialized_::<VecDeque<T, A>>(self_ref_d1)();
            let cap_d1 = self.capacity();
            //@ close [fd1]ref_initialized_::<VecDeque<T, A>>(self_ref_d1)();
            //@ close_frac_borrow(fd1, ref_initialized_(self_ref_d1));
            //@ end_lifetime(k_d1);
            //@ end_share_VecDeque(self);
            if !(dst_end <= cap_d1) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        if cfg!(debug_assertions) { //~allow_dead_code
            let src_end = unsafe { wrapped_index_add_usize__VeriFast_wrapper(src, len) };
            //@ let k_d2 = begin_lifetime();
            //@ share_VecDeque(k_d2, self);
            //@ let self_ref_d2 = precreate_ref(self);
            //@ init_ref_VecDeque_(self_ref_d2);
            //@ open_frac_borrow(k_d2, ref_initialized_(self_ref_d2), 1/2);
            //@ open [?fd2]ref_initialized_::<VecDeque<T, A>>(self_ref_d2)();
            let cap_d2 = self.capacity();
            //@ close [fd2]ref_initialized_::<VecDeque<T, A>>(self_ref_d2)();
            //@ close_frac_borrow(fd2, ref_initialized_(self_ref_d2));
            //@ end_lifetime(k_d2);
            //@ end_share_VecDeque(self);
            if !(src_end <= cap_d2) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        //@ assert *self |-> ?self_p0;
        //@ open VecDeque_raw(t, self_p0, alloc_id, buf_ptr, cap, head, len0);
        //@ RawVec_offset_valid::<T, A>(src.0);
        //@ RawVec_offset_valid::<T, A>(dst.0);
        //@ close VecDeque_raw(t, self_p0, alloc_id, buf_ptr, cap, head, len0);
        //@ let k_p1 = begin_lifetime();
        //@ share_VecDeque(k_p1, self);
        //@ let self_ref_p1 = precreate_ref(self);
        //@ init_ref_VecDeque_(self_ref_p1);
        //@ open_frac_borrow(k_p1, ref_initialized_(self_ref_p1), 1/2);
        //@ open [?fp1]ref_initialized_::<VecDeque<T, A>>(self_ref_p1)();
        let p1 = self.ptr();
        //@ close [fp1]ref_initialized_::<VecDeque<T, A>>(self_ref_p1)();
        //@ close_frac_borrow(fp1, ref_initialized_(self_ref_p1));
        //@ end_lifetime(k_p1);
        //@ end_share_VecDeque(self);
        // SAFETY: Upheld by caller.
        unsafe {
            let src_p: *const T = p1.add(src.as_index());
            //@ let k_p2 = begin_lifetime();
            //@ share_VecDeque(k_p2, self);
            //@ let self_ref_p2 = precreate_ref(self);
            //@ init_ref_VecDeque_(self_ref_p2);
            //@ open_frac_borrow(k_p2, ref_initialized_(self_ref_p2), 1/2);
            //@ open [?fp2]ref_initialized_::<VecDeque<T, A>>(self_ref_p2)();
            let p2 = self.ptr();
            //@ close [fp2]ref_initialized_::<VecDeque<T, A>>(self_ref_p2)();
            //@ close_frac_borrow(fp2, ref_initialized_(self_ref_p2));
            //@ end_lifetime(k_p2);
            //@ end_share_VecDeque(self);
            let dst_p = p2.add(dst.as_index());
            //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
            //@ let q_lft = lifetime_token_trade(flft, 1/2, alloc_id.lft);
            //@ open_array_at_lft::<T>(buf_ptr + src.0, q_lft / 2);
            //@ open_array_at_lft_::<T>(buf_ptr + dst.0, q_lft / 2);
            ptr::copy_nonoverlapping(src_p, dst_p, len);
            //@ array_to_array_::<T>(buf_ptr + src.0);
            //@ close_array_at_lft_::<T>(buf_ptr + src.0);
            //@ close_array_at_lft::<T>(buf_ptr + dst.0);
            //@ lifetime_token_trade_back(q_lft, alloc_id.lft);
        }
    }

    /// Copies a potentially wrapping block of memory len long from src to dest.
    /// (abs(dst - src) + len) must be no larger than capacity() (There must be at
    /// most one continuous overlapping region between src and dest).
    unsafe fn wrap_copy(&mut self, src: WrappedIndex, dst: WrappedIndex, len: usize)
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*& VecDeque_raw(t, self0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len0) &*&
        0 <= src.0 &*& 0 <= dst.0 &*& 0 <= len &*&
        (if cap == 0 { src.0 == 0 &*& dst.0 == 0 &*& len == 0 } else { src.0 < cap &*& dst.0 < cap }) &*&
        (if src.0 >= dst.0 {
            if src.0 - dst.0 <= cap - (src.0 - dst.0) { src.0 - dst.0 } else { cap - (src.0 - dst.0) }
        } else {
            if dst.0 - src.0 <= cap - (dst.0 - src.0) { dst.0 - src.0 } else { cap - (dst.0 - src.0) }
        }) + len <= cap &*&
        WrapCopySrcDstOpt_::<T>(std::mem::size_of::<T>() == 0, alloc_id.lft, buf_ptr, cap, src.0, dst.0, len, ?vs);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& VecDeque_raw(t, self1, alloc_id, buf_ptr, cap, head, len0) &*&
        WrapCopyResultOpt_::<T>(std::mem::size_of::<T>() == 0, alloc_id.lft, buf_ptr, cap, src.0, dst.0, len, vs);
    @*/
    {
        //@ VecDeque_raw_inv2();
        //@ assert WrapCopySrcDstOpt_::<T>(_, alloc_id.lft, buf_ptr, cap, ?s0, ?d0, ?len_v, vs);
        if cfg!(debug_assertions) { //~allow_dead_code
            let da1 = src.abs_diff(dst);
            //@ let k_d1 = begin_lifetime();
            //@ share_VecDeque(k_d1, self);
            //@ let self_ref_d1 = precreate_ref(self);
            //@ init_ref_VecDeque_k(k_d1, self_ref_d1);
            //@ open_frac_borrow(k_d1, ref_initialized_(self_ref_d1), 1/2);
            //@ open [?fd1]ref_initialized_::<VecDeque<T, A>>(self_ref_d1)();
            let c1 = self.capacity();
            //@ close [fd1]ref_initialized_::<VecDeque<T, A>>(self_ref_d1)();
            //@ close_frac_borrow(fd1, ref_initialized_(self_ref_d1));
            //@ end_lifetime(k_d1);
            //@ end_share_VecDeque(self);
            let da2 = src.abs_diff(dst);
            let m = usize_min__VeriFast_wrapper(da1, c1 - da2);
            let lhs = m + len;
            //@ let k_d2 = begin_lifetime();
            //@ share_VecDeque(k_d2, self);
            //@ let self_ref_d2 = precreate_ref(self);
            //@ init_ref_VecDeque_k(k_d2, self_ref_d2);
            //@ open_frac_borrow(k_d2, ref_initialized_(self_ref_d2), 1/2);
            //@ open [?fd2]ref_initialized_::<VecDeque<T, A>>(self_ref_d2)();
            let c2 = self.capacity();
            //@ close [fd2]ref_initialized_::<VecDeque<T, A>>(self_ref_d2)();
            //@ close_frac_borrow(fd2, ref_initialized_(self_ref_d2));
            //@ end_lifetime(k_d2);
            //@ end_share_VecDeque(self);
            if !(lhs <= c2) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }

        // If T is a ZST, don't do any copying.
        if T::IS_ZST {
            //@ open WrapCopySrcDstOpt_::<T>(true, alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            //@ close WrapCopyResultOpt_::<T>(true, alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            return;
        }
        let dst_ref = &dst;
        let dst_ptr = &raw const *dst_ref;
        if unsafe { src.eq_wrapped_ptr__VeriFast_wrapper(dst_ptr) } {
            //@ open WrapCopySrcDstOpt_::<T>(false, alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            //@ open WrapCopySrcDst_::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            //@ close WrapCopyResult_::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            //@ close WrapCopyResultOpt_::<T>(false, alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            return;
        }
        if len == 0 {
            //@ open WrapCopySrcDstOpt_::<T>(false, alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            //@ open WrapCopySrcDst_::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            //@ close WrapCopyResult_::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            //@ close WrapCopyResultOpt_::<T>(false, alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            return;
        }

        //@ open WrapCopySrcDstOpt_::<T>(false, alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
        //@ VecDeque_raw_inv2();
        let ws = {
            //@ let k_ws = begin_lifetime();
            //@ share_VecDeque(k_ws, self);
            //@ let self_ref_ws = precreate_ref(self);
            //@ init_ref_VecDeque_k(k_ws, self_ref_ws);
            //@ open_frac_borrow(k_ws, ref_initialized_(self_ref_ws), 1/2);
            //@ open [?fws]ref_initialized_::<VecDeque<T, A>>(self_ref_ws)();
            let w = self.wrap_sub(dst, src.as_index());
            //@ close [fws]ref_initialized_::<VecDeque<T, A>>(self_ref_ws)();
            //@ close_frac_borrow(fws, ref_initialized_(self_ref_ws));
            //@ end_lifetime(k_ws);
            //@ end_share_VecDeque(self);
            w
        };
        //@ wrap_sub_simplify(d0, s0, cap);
        let len_ref = &len;
        let len_ptr = &raw const *len_ref;
        let dst_after_src = unsafe { ws.lt_usize_ptr__VeriFast_wrapper(len_ptr) };

        let cap_s = {
            //@ let k_cs = begin_lifetime();
            //@ share_VecDeque(k_cs, self);
            //@ let self_ref_cs = precreate_ref(self);
            //@ init_ref_VecDeque_k(k_cs, self_ref_cs);
            //@ open_frac_borrow(k_cs, ref_initialized_(self_ref_cs), 1/2);
            //@ open [?fcs]ref_initialized_::<VecDeque<T, A>>(self_ref_cs)();
            let c = self.capacity();
            //@ close [fcs]ref_initialized_::<VecDeque<T, A>>(self_ref_cs)();
            //@ close_frac_borrow(fcs, ref_initialized_(self_ref_cs));
            //@ end_lifetime(k_cs);
            //@ end_share_VecDeque(self);
            c
        };
        let src_pre_wrap_len = cap_s - src.as_index();
        let cap_d = {
            //@ let k_cd = begin_lifetime();
            //@ share_VecDeque(k_cd, self);
            //@ let self_ref_cd = precreate_ref(self);
            //@ init_ref_VecDeque_k(k_cd, self_ref_cd);
            //@ open_frac_borrow(k_cd, ref_initialized_(self_ref_cd), 1/2);
            //@ open [?fcd]ref_initialized_::<VecDeque<T, A>>(self_ref_cd)();
            let c = self.capacity();
            //@ close [fcd]ref_initialized_::<VecDeque<T, A>>(self_ref_cd)();
            //@ close_frac_borrow(fcd, ref_initialized_(self_ref_cd));
            //@ end_lifetime(k_cd);
            //@ end_share_VecDeque(self);
            c
        };
        let dst_pre_wrap_len = cap_d - dst.as_index();
        let src_wraps = src_pre_wrap_len < len;
        let dst_wraps = dst_pre_wrap_len < len;

        match (dst_after_src, src_wraps, dst_wraps) {
            (_, false, false) => {
                // src doesn't wrap, dst doesn't wrap
                //@ wc_case1_prep::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v);
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(src, dst, len);
                }
                //@ wc_case1_finish::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            }
            (false, false, true) => {
                // dst before src, src doesn't wrap, dst wraps
                //@ wc_case2_prep::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v);
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(src, dst, dst_pre_wrap_len);
                    //@ wc_case2_mid::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
                    self.copy(
                        src.add(dst_pre_wrap_len),
                        WrappedIndex::zero(),
                        len - dst_pre_wrap_len,
                    );
                }
                //@ wc_case2_finish::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            }
            (true, false, true) => {
                // src before dst, src doesn't wrap, dst wraps
                //@ wc_case3_prep::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v);
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(
                        src.add(dst_pre_wrap_len),
                        WrappedIndex::zero(),
                        len - dst_pre_wrap_len,
                    );
                    //@ wc_case3_mid::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
                    self.copy(src, dst, dst_pre_wrap_len);
                }
                //@ finish_copy_right::<T>(alloc_id.lft, buf_ptr, s0, d0, dst_pre_wrap_len, take(dst_pre_wrap_len, vs));
                //@ close RingArc_::<T>(alloc_id.lft, buf_ptr, cap, d0, len_v, vs);
                //@ close ParkedRingArc_::<T>(alloc_id.lft, buf_ptr, cap, s0, wrap_sub_fix(d0, s0, cap));
                //@ close WrapCopyResult_::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
                //@ close WrapCopyResultOpt_::<T>(false, alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            }
            (false, true, false) => {
                // dst before src, src wraps, dst doesn't wrap
                //@ wc_case4_prep::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v);
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(src, dst, src_pre_wrap_len);
                    //@ wc_case4_mid::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
                    self.copy(
                        WrappedIndex::zero(),
                        dst.add(src_pre_wrap_len),
                        len - src_pre_wrap_len,
                    );
                }
                //@ wc_case4_finish::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs);
            }
            (true, true, false) => {
                // src before dst, src wraps, dst doesn't wrap
                //@ wc_case5_prep::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v);
                //@ assert WcCase5S1::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, ?c5_vs2);
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(
                        WrappedIndex::zero(),
                        dst.add(src_pre_wrap_len),
                        len - src_pre_wrap_len,
                    );
                    //@ wc_case5_mid::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, c5_vs2);
                    //@ assert WcCase5S2::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, ?c5_vs1);
                    self.copy(src, dst, src_pre_wrap_len);
                }
                //@ wc_case5_finish::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, c5_vs1);
            }
            (false, true, true) => {
                // dst before src, src wraps, dst wraps
                if cfg!(debug_assertions) { //~allow_dead_code
                    if !(dst_pre_wrap_len > src_pre_wrap_len) {
                        unsafe { core::hint::unreachable_unchecked(); }
                    }
                }
                let delta = dst_pre_wrap_len - src_pre_wrap_len;
                //@ wc_case6_prep::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v);
                //@ assert WcCase6S1::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, ?c6_vs1);
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(src, dst, src_pre_wrap_len);
                    //@ wc_case6_mid1::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, c6_vs1);
                    //@ assert WcCase6S2::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, ?c6_vs2a);
                    self.copy(WrappedIndex::zero(), dst.add(src_pre_wrap_len), delta);
                    //@ wc_case6_mid2::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, c6_vs2a);
                    //@ assert WcCase6S3::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, ?c6_vs2b);
                    self.copy(
                        WrappedIndex::from_arbitrary_number(delta),
                        WrappedIndex::zero(),
                        len - dst_pre_wrap_len,
                    );
                }
                //@ wc_case6_finish::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, c6_vs2b);
            }
            (true, true, true) => {
                // src before dst, src wraps, dst wraps
                if cfg!(debug_assertions) { //~allow_dead_code
                    if !(src_pre_wrap_len > dst_pre_wrap_len) {
                        unsafe { core::hint::unreachable_unchecked(); }
                    }
                }
                let delta = src_pre_wrap_len - dst_pre_wrap_len;
                //@ wc_case7_prep::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v);
                //@ assert WcCase7S1::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, ?c7_vs2);
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(
                        WrappedIndex::zero(),
                        WrappedIndex::from_arbitrary_number(delta),
                        len - src_pre_wrap_len,
                    );
                    //@ wc_case7_mid1::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, c7_vs2);
                    //@ assert WcCase7S2::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, ?c7_vs1b);
                    self.copy(
                        WrappedIndex::from_arbitrary_number({
                            //@ let k_c7 = begin_lifetime();
                            //@ share_VecDeque(k_c7, self);
                            //@ let self_ref_c7 = precreate_ref(self);
                            //@ init_ref_VecDeque_k(k_c7, self_ref_c7);
                            //@ open_frac_borrow(k_c7, ref_initialized_(self_ref_c7), 1/2);
                            //@ open [?fc7]ref_initialized_::<VecDeque<T, A>>(self_ref_c7)();
                            let c7 = self.capacity();
                            //@ close [fc7]ref_initialized_::<VecDeque<T, A>>(self_ref_c7)();
                            //@ close_frac_borrow(fc7, ref_initialized_(self_ref_c7));
                            //@ end_lifetime(k_c7);
                            //@ end_share_VecDeque(self);
                            c7 - delta
                        }),
                        WrappedIndex::zero(),
                        delta,
                    );
                    //@ wc_case7_mid2::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, c7_vs1b);
                    //@ assert WcCase7S3::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, ?c7_vs1a);
                    self.copy(src, dst, dst_pre_wrap_len);
                }
                //@ wc_case7_finish::<T>(alloc_id.lft, buf_ptr, cap, s0, d0, len_v, vs, c7_vs1a);
            }
        }
    }

    /// Copies all values from `src` to `dst`, wrapping around if needed.
    /// Assumes capacity is sufficient.
    #[inline]
    unsafe fn copy_slice(&mut self, dst: WrappedIndex, src: &[T])
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*& VecDeque_raw(t, self0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len0) &*&
        0 <= dst.0 &*& dst.0 <= cap &*& src.len() <= cap &*&
        [?fsrc](src as *T)[..src.len()] |-> ?vs &*&
        if src.len() <= cap - dst.0 {
            array_at_lft_::<T>(alloc_id.lft, buf_ptr + dst.0, src.len(), _)
        } else {
            array_at_lft_::<T>(alloc_id.lft, buf_ptr, src.len() - (cap - dst.0), _) &*&
            array_at_lft_::<T>(alloc_id.lft, buf_ptr + dst.0, cap - dst.0, _)
        };
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& VecDeque_raw(t, self1, alloc_id, buf_ptr, cap, head, len0) &*&
        [fsrc](src as *T)[..src.len()] |-> vs &*&
        if src.len() <= cap - dst.0 {
            array_at_lft::<T>(alloc_id.lft, buf_ptr + dst.0, src.len(), vs)
        } else {
            array_at_lft::<T>(alloc_id.lft, buf_ptr + dst.0, cap - dst.0, take(cap - dst.0, vs)) &*&
            array_at_lft::<T>(alloc_id.lft, buf_ptr, src.len() - (cap - dst.0), drop(cap - dst.0, vs))
        };
    @*/
    {
        //@ assert lifetime_token(?flft);
        //@ VecDeque_raw_inv2();
        if cfg!(debug_assertions) { //~allow_dead_code
            let slen_d = src.len();
            //@ let k_d = begin_lifetime();
            //@ share_VecDeque(k_d, self);
            //@ let self_ref_d = precreate_ref(self);
            //@ init_ref_VecDeque_(self_ref_d);
            //@ open_frac_borrow(k_d, ref_initialized_(self_ref_d), 1/2);
            //@ open [?fd]ref_initialized_::<VecDeque<T, A>>(self_ref_d)();
            let cap_d = self.capacity();
            //@ close [fd]ref_initialized_::<VecDeque<T, A>>(self_ref_d)();
            //@ close_frac_borrow(fd, ref_initialized_(self_ref_d));
            //@ end_lifetime(k_d);
            //@ end_share_VecDeque(self);
            if !(slen_d <= cap_d) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        //@ let k_hr = begin_lifetime();
        //@ share_VecDeque(k_hr, self);
        //@ let self_ref_hr = precreate_ref(self);
        //@ init_ref_VecDeque_(self_ref_hr);
        //@ open_frac_borrow(k_hr, ref_initialized_(self_ref_hr), 1/2);
        //@ open [?fhr]ref_initialized_::<VecDeque<T, A>>(self_ref_hr)();
        let cap_hr = self.capacity();
        //@ close [fhr]ref_initialized_::<VecDeque<T, A>>(self_ref_hr)();
        //@ close_frac_borrow(fhr, ref_initialized_(self_ref_hr));
        //@ end_lifetime(k_hr);
        //@ end_share_VecDeque(self);
        let head_room = cap_hr - dst.as_index();
        //@ assert *self |-> ?self_c0;
        //@ open VecDeque_raw(t, self_c0, alloc_id, buf_ptr, cap, head, len0);
        //@ RawVec_offset_valid::<T, A>(dst.0);
        //@ close VecDeque_raw(t, self_c0, alloc_id, buf_ptr, cap, head, len0);
        if src.len() <= head_room {
            let sp = slice_as_ptr__VeriFast_wrapper(src);
            //@ let k_p = begin_lifetime();
            //@ share_VecDeque(k_p, self);
            //@ let self_ref_p = precreate_ref(self);
            //@ init_ref_VecDeque_(self_ref_p);
            //@ open_frac_borrow(k_p, ref_initialized_(self_ref_p), 1/2);
            //@ open [?fp]ref_initialized_::<VecDeque<T, A>>(self_ref_p)();
            let p = self.ptr();
            //@ close [fp]ref_initialized_::<VecDeque<T, A>>(self_ref_p)();
            //@ close_frac_borrow(fp, ref_initialized_(self_ref_p));
            //@ end_lifetime(k_p);
            //@ end_share_VecDeque(self);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                let dp = p.add(dst.as_index());
                //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
                //@ let q_lft = lifetime_token_trade(flft, 1/2, alloc_id.lft);
                //@ open_array_at_lft_::<T>(buf_ptr + dst.0, q_lft);
                ptr::copy_nonoverlapping(sp, dp, src.len());
                //@ close_array_at_lft::<T>(buf_ptr + dst.0);
                //@ lifetime_token_trade_back(q_lft, alloc_id.lft);
            }
        } else {
            let (left, right) = unsafe { slice_split_at__VeriFast_wrapper(src, head_room) };
            //@ array_split::<T>(src as *T, head_room);
            //@ close ParkedArray::<T>(fsrc, (src as *T) + head_room, src.len() - head_room, drop(head_room, vs));
            let lp = slice_as_ptr__VeriFast_wrapper(left);
            //@ let k_p1 = begin_lifetime();
            //@ share_VecDeque(k_p1, self);
            //@ let self_ref_p1 = precreate_ref(self);
            //@ init_ref_VecDeque_(self_ref_p1);
            //@ open_frac_borrow(k_p1, ref_initialized_(self_ref_p1), 1/2);
            //@ open [?fp1]ref_initialized_::<VecDeque<T, A>>(self_ref_p1)();
            let p1 = self.ptr();
            //@ close [fp1]ref_initialized_::<VecDeque<T, A>>(self_ref_p1)();
            //@ close_frac_borrow(fp1, ref_initialized_(self_ref_p1));
            //@ end_lifetime(k_p1);
            //@ end_share_VecDeque(self);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                let dp1 = p1.add(dst.as_index());
                //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
                //@ let q_lft1 = lifetime_token_trade(flft, 1/2, alloc_id.lft);
                //@ open_array_at_lft_::<T>(buf_ptr + dst.0, q_lft1);
                ptr::copy_nonoverlapping(lp, dp1, left.len());
                //@ close_array_at_lft::<T>(buf_ptr + dst.0);
                //@ lifetime_token_trade_back(q_lft1, alloc_id.lft);
                //@ close ParkedArray::<T>(fsrc, src as *T, head_room, take(head_room, vs));
                //@ open ParkedArray::<T>(fsrc, (src as *T) + head_room, src.len() - head_room, drop(head_room, vs));
                let rp = slice_as_ptr__VeriFast_wrapper(right);
                //@ let k_p2 = begin_lifetime();
                //@ share_VecDeque(k_p2, self);
                //@ let self_ref_p2 = precreate_ref(self);
                //@ init_ref_VecDeque_(self_ref_p2);
                //@ open_frac_borrow(k_p2, ref_initialized_(self_ref_p2), 1/2);
                //@ open [?fp2]ref_initialized_::<VecDeque<T, A>>(self_ref_p2)();
                let p2 = self.ptr();
                //@ close [fp2]ref_initialized_::<VecDeque<T, A>>(self_ref_p2)();
                //@ close_frac_borrow(fp2, ref_initialized_(self_ref_p2));
                //@ end_lifetime(k_p2);
                //@ end_share_VecDeque(self);
                //@ let q_lft2 = lifetime_token_trade(flft, 1/2, alloc_id.lft);
                //@ open_array_at_lft_::<T>(buf_ptr, q_lft2);
                ptr::copy_nonoverlapping(rp, p2, right.len());
                //@ close_array_at_lft::<T>(buf_ptr);
                //@ lifetime_token_trade_back(q_lft2, alloc_id.lft);
                //@ open ParkedArray::<T>(fsrc, src as *T, head_room, take(head_room, vs));
            }
            //@ array_join::<T>(src as *T);
        }
    }

    /// Copies all values from `src` to `dst` in reversed order, wrapping around if needed.
    /// Assumes capacity is sufficient.
    /// Equivalent to calling [`VecDeque::copy_slice`] with a [reversed](https://doc.rust-lang.org/std/primitive.slice.html#method.reverse) slice.
    #[inline]
    unsafe fn copy_slice_reversed(&mut self, dst: WrappedIndex, src: &[T]) {
        /// # Safety
        ///
        /// See [`ptr::copy_nonoverlapping`].
        unsafe fn copy_nonoverlapping_reversed<T>(src: *const T, dst: *mut T, count: usize) {
            for i in 0..count {
                // SAFETY: Upheld by caller.
                unsafe { ptr::copy_nonoverlapping(src.add(count - 1 - i), dst.add(i), 1) };
            }
        }

        debug_assert!(src.len() <= self.capacity());
        let head_room = self.capacity() - dst.as_index();
        if src.len() <= head_room {
            // ignore-tidy-undocumented-unsafe
            unsafe {
                copy_nonoverlapping_reversed(
                    src.as_ptr(),
                    self.ptr().add(dst.as_index()),
                    src.len(),
                );
            }
        } else {
            let (left, right) = src.split_at(src.len() - head_room);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                copy_nonoverlapping_reversed(
                    right.as_ptr(),
                    self.ptr().add(dst.as_index()),
                    right.len(),
                );
                copy_nonoverlapping_reversed(left.as_ptr(), self.ptr(), left.len());
            }
        }
    }

    /// Writes all values from `iter` to `dst`.
    ///
    /// # Safety
    ///
    /// Assumes no wrapping around happens.
    /// Assumes capacity is sufficient.
    #[inline]
    unsafe fn write_iter(
        &mut self,
        dst: WrappedIndex,
        iter: impl Iterator<Item = T>,
        written: &mut usize,
    ) {
        // ignore-tidy-undocumented-unsafe
        iter.enumerate().for_each(|(i, element)| unsafe {
            self.buffer_write(dst.add(i), element);
            *written += 1;
        });
    }

    /// Writes all values from `iter` to `dst`, wrapping
    /// at the end of the buffer and returns the number
    /// of written values.
    ///
    /// # Safety
    ///
    /// Assumes that `iter` yields at most `len` items.
    /// Assumes capacity is sufficient.
    unsafe fn write_iter_wrapping<I: Iterator<Item = T>>(
        &mut self,
        dst: WrappedIndex,
        mut iter: I,
        len: usize,
    ) -> usize
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*& VecDeque_raw(t, self0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len0) &*&
        RingBuf::<T>(alloc_id.lft, t, buf_ptr, cap, head, len0) &*&
        IterBound(t, iter, len) &*&
        len0 + len <= cap &*&
        dst.0 == wrap_idx(wrapping_add_usize(head, len0), cap);
    @*/
    /*@
    ens thread_token(t) &*&
        0 <= result &*& result <= len &*&
        *self |-> ?self1 &*& VecDeque_raw(t, self1, alloc_id, buf_ptr, cap, head, len0 + result) &*&
        RingBuf::<T>(alloc_id.lft, t, buf_ptr, cap, head, len0 + result);
    @*/
    {
        struct Guard<'a, T, A: Allocator> {
            deque: &'a mut VecDeque<T, A>,
            written: usize,
        }

        impl<'a, T, A: Allocator> Drop for Guard<'a, T, A> {
            fn drop(&mut self) {
                self.deque.len += self.written;
            }
        }

        //@ VecDeque_raw_inv2();
        let cap_now = {
            //@ let k_cap = begin_lifetime();
            //@ share_VecDeque(k_cap, self);
            //@ let self_ref_cap = precreate_ref(self);
            //@ init_ref_VecDeque_k(k_cap, self_ref_cap);
            //@ open_frac_borrow(k_cap, ref_initialized_(self_ref_cap), 1/2);
            //@ open [?fcap]ref_initialized_::<VecDeque<T, A>>(self_ref_cap)();
            let c = self.capacity();
            //@ close [fcap]ref_initialized_::<VecDeque<T, A>>(self_ref_cap)();
            //@ close_frac_borrow(fcap, ref_initialized_(self_ref_cap));
            //@ end_lifetime(k_cap);
            //@ end_share_VecDeque(self);
            c
        };
        let head_room = cap_now - dst.as_index();

        let res = {
            let mut guard = Guard { deque: self, written: 0 };

            if head_room >= len {
                //@ open_points_to(&guard);
                //@ points_to_limits(&guard.written);
                //@ write_iter_nowrap_prep::<T>(std::mem::size_of::<T>() == 0, alloc_id.lft, t, buf_ptr, cap, head, len0, dst.0, len);
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    write_iter_call__VeriFast_wrapper(guard.deque, dst, iter, &mut guard.written);
                }
                //@ assert IterExhausted(t, ?k_nw);
                //@ leak IterExhausted(t, k_nw);
                //@ write_iter_nowrap_finish::<T>(std::mem::size_of::<T>() == 0, alloc_id.lft, t, buf_ptr, cap, head, len0, dst.0, len, k_nw);
            } else {
                //@ open_points_to(&guard);
                //@ points_to_limits(&guard.written);
                //@ write_iter_wrap_prep::<T>(std::mem::size_of::<T>() == 0, alloc_id.lft, t, buf_ptr, cap, head, len0, dst.0, len);
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    write_iter_call__VeriFast_wrapper(
                        guard.deque,
                        dst,
                        by_ref_take__VeriFast_wrapper(&mut iter, head_room),
                        &mut guard.written,
                    );
                    //@ assert IterExhausted(t, ?k1);
                    //@ write_iter_wrap_mid::<T>(std::mem::size_of::<T>() == 0, alloc_id.lft, t, buf_ptr, cap, head, len0, dst.0, len, k1);
                    write_iter_call__VeriFast_wrapper(
                        guard.deque,
                        WrappedIndex::zero(),
                        iter_unlock__VeriFast_wrapper(iter),
                        &mut guard.written,
                    );
                    //@ assert IterExhausted(t, ?k2);
                    //@ leak IterExhausted(t, k2);
                    //@ write_iter_wrap_finish::<T>(std::mem::size_of::<T>() == 0, alloc_id.lft, t, buf_ptr, cap, head, len0, dst.0, len, k1, k2);
                };
            }

            let w_ret = guard.written;
            //@ close_points_to(&guard);
            //@ assert guard |-> ?g_final;
            //@ close exists::<pair<thread_id_t, pair<*VecDeque<T, A>, usize>>>(pair(t, pair(self, w_ret)));
            //@ close exists(g_final);
            unsafe { prep_write_iter_guard_drop__VeriFast_wrapper::<T, A, Guard<'_, T, A>>(); }
            w_ret
        };
        //@ close exists::<pair<thread_id_t, *VecDeque<T, A>>>(pair(t, self));
        unsafe { finish_write_iter_guard_drop__VeriFast_wrapper::<T, A>(); }
        res
    }

    /// Frobs the head and tail sections around to handle the fact that we
    /// just reallocated. Unsafe because it trusts old_capacity.
    #[inline]
    unsafe fn handle_capacity_increase(&mut self, old_capacity: usize)
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*& VecDeque_raw(t, self0, ?alloc_id, ?buf_ptr, ?new_cap, ?head, ?len) &*&
        old_capacity <= new_cap &*& len <= old_capacity &*&
        (if old_capacity == 0 { head == 0 } else { head < old_capacity }) &*&
        RingBuf::<T>(alloc_id.lft, t, buf_ptr, old_capacity, head, len) &*&
        array_at_lft_::<T>(alloc_id.lft, buf_ptr + old_capacity, new_cap - old_capacity, _);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& VecDeque_raw(t, self1, alloc_id, buf_ptr, new_cap, ?final_head, len) &*&
        RingBuf::<T>(alloc_id.lft, t, buf_ptr, new_cap, final_head, len);
    @*/
    {
        //@ VecDeque_raw_inv2();
        //@ let k_nc = begin_lifetime();
        //@ share_VecDeque(k_nc, self);
        //@ let self_ref_nc = precreate_ref(self);
        //@ init_ref_VecDeque_(self_ref_nc);
        //@ open_frac_borrow(k_nc, ref_initialized_(self_ref_nc), 1/2);
        //@ open [?fnc]ref_initialized_::<VecDeque<T, A>>(self_ref_nc)();
        let new_capacity = self.capacity();
        //@ close [fnc]ref_initialized_::<VecDeque<T, A>>(self_ref_nc)();
        //@ close_frac_borrow(fnc, ref_initialized_(self_ref_nc));
        //@ end_lifetime(k_nc);
        //@ end_share_VecDeque(self);
        if cfg!(debug_assertions) { //~allow_dead_code
            if !(new_capacity >= old_capacity) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }

        // Move the shortest contiguous section of the ring buffer
        //
        // H := head
        // L := last element (`self.to_physical_idx(self.len - 1)`)
        //
        //    H             L
        //   [o o o o o o o o ]
        //    H             L
        // A [o o o o o o o o . . . . . . . . ]
        //        L H
        //   [o o o o o o o o ]
        //          H             L
        // B [. . . o o o o o o o o . . . . . ]
        //              L H
        //   [o o o o o o o o ]
        //              L                 H
        // C [o o o o o o . . . . . . . . o o ]

        // can't use is_contiguous() because the capacity is already updated.
        //@ assert *self |-> ?self_a;
        //@ VecDeque_raw_inv2();
        //@ open_points_to(self);
        //@ let h_ref = precreate_ref(&(*self).head);
        //@ init_ref_readonly(h_ref, 1/2);
        let is_contig = unsafe { self.head.le_usize__VeriFast_wrapper(old_capacity - self.len) };
        //@ end_ref_readonly(h_ref);
        //@ close_points_to(self);
        if is_contig {
            // A
            // Nop
            //@ open RingBuf::<T>(alloc_id.lft, t, buf_ptr, old_capacity, head, len);
            //@ close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr, head);
            //@ ptr_add_assoc::<T>(buf_ptr, head + len, old_capacity - head - len);
            //@ array_at_lft__join::<T>(buf_ptr + head + len);
            //@ open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr, head);
            //@ close RingBuf::<T>(alloc_id.lft, t, buf_ptr, new_cap, head, len);
        } else {
            //@ open_points_to(self);
            let head_len = old_capacity - self.head.as_index();
            let tail_len = self.len - head_len;
            //@ close_points_to(self);
            if head_len > tail_len && new_capacity - old_capacity >= tail_len {
                // B
                //@ open RingBuf::<T>(alloc_id.lft, t, buf_ptr, old_capacity, head, len);
                //@ assert array_at_lft::<T>(alloc_id.lft, buf_ptr + head, head_len, ?front);
                //@ close ParkedArrayAtLft::<T>(alloc_id.lft, buf_ptr + head, head_len, front);
                //@ close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + tail_len, old_capacity - len);
                //@ array_at_lft__split::<T>(buf_ptr + old_capacity, tail_len);
                //@ ptr_add_assoc::<T>(buf_ptr, old_capacity, tail_len);
                //@ close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + old_capacity + tail_len, new_cap - old_capacity - tail_len);
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy_nonoverlapping(
                        WrappedIndex::zero(),
                        WrappedIndex::from_arbitrary_number(old_capacity),
                        tail_len,
                    );
                }
                //@ open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + tail_len, old_capacity - len);
                //@ array_at_lft__join::<T>(buf_ptr);
                //@ assert array_at_lft::<T>(alloc_id.lft, buf_ptr + old_capacity, tail_len, ?back);
                //@ open ParkedArrayAtLft::<T>(alloc_id.lft, buf_ptr + head, head_len, front);
                //@ ptr_add_assoc::<T>(buf_ptr, head, head_len);
                //@ array_at_lft_join_exact::<T>(alloc_id.lft, buf_ptr + head, head_len, front, tail_len, back);
                //@ foreach_append(front, back);
                //@ open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + old_capacity + tail_len, new_cap - old_capacity - tail_len);
                //@ close RingBuf::<T>(alloc_id.lft, t, buf_ptr, new_cap, head, len);
            } else {
                // C
                let new_head = WrappedIndex::from_arbitrary_number(new_capacity - head_len);
                //@ open RingBuf::<T>(alloc_id.lft, t, buf_ptr, old_capacity, head, len);
                //@ assert array_at_lft::<T>(alloc_id.lft, buf_ptr, tail_len, ?back);
                //@ close ParkedArrayAtLft::<T>(alloc_id.lft, buf_ptr, tail_len, back);
                //@ assert array_at_lft::<T>(alloc_id.lft, buf_ptr + head, head_len, ?front);
                //@ close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + tail_len, old_capacity - len);
                //@ ptr_add_assoc::<T>(buf_ptr, head, head_len);
                /*@
                {
                    if new_head.0 == head {
                        open array_at_lft_::<T>(alloc_id.lft, buf_ptr + old_capacity, 0, _);
                    } else if old_capacity <= new_head.0 {
                        array_at_lft__split::<T>(buf_ptr + old_capacity, new_head.0 - old_capacity);
                        ptr_add_assoc::<T>(buf_ptr, old_capacity, new_head.0 - old_capacity);
                        close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + old_capacity, new_head.0 - old_capacity);
                        close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + new_head.0, head_len);
                    } else {
                        close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + old_capacity, new_head.0 - head);
                    }
                    array_at_lft_to_array_at_lft_::<T>(buf_ptr + head);
                    close CopySrcDst_::<T>(alloc_id.lft, buf_ptr, head, new_head.0, head_len, map(some, front));
                }
                @*/
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    // can't use copy_nonoverlapping here, because if e.g. head_len = 2
                    // and new_capacity = old_capacity + 1, then the heads overlap.
                    self.copy(
                        {
                            //@ open_points_to(self);
                            let h = self.head;
                            //@ close_points_to(self);
                            h
                        },
                        new_head,
                        head_len,
                    );
                }
                //@ open CopyResult_::<T>(alloc_id.lft, buf_ptr, head, new_head.0, head_len, map(some, front));
                //@ array_at_lft__to_array_at_lft::<T>(buf_ptr + new_head.0, front);
                /*@
                {
                    open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + tail_len, old_capacity - len);
                    if new_head.0 != head {
                        if old_capacity <= new_head.0 {
                            open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + head, head_len);
                            open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + old_capacity, new_head.0 - old_capacity);
                            array_at_lft__join::<T>(buf_ptr + head);
                        } else {
                            open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + head, new_head.0 - head);
                        }
                        ptr_add_assoc::<T>(buf_ptr, tail_len, old_capacity - len);
                        array_at_lft__join::<T>(buf_ptr + tail_len);
                    }
                    open ParkedArrayAtLft::<T>(alloc_id.lft, buf_ptr, tail_len, back);
                }
                @*/
                //@ assert *self |-> ?self_c1;
                //@ open VecDeque_raw(t, self_c1, alloc_id, buf_ptr, new_cap, head, len);
                //@ open_points_to(self);
                self.head = new_head;
                //@ close_points_to(self);
                //@ assert *self |-> ?self_c2;
                //@ close VecDeque_raw(t, self_c2, alloc_id, buf_ptr, new_cap, new_head.0, len);
                //@ close RingBuf::<T>(alloc_id.lft, t, buf_ptr, new_cap, new_head.0, len);
            }
        }
        if cfg!(debug_assertions) { //~allow_dead_code
            //@ assert *self |-> ?self_e;
            //@ VecDeque_raw_inv2();
            //@ assert VecDeque_raw(t, self_e, alloc_id, buf_ptr, new_cap, ?fin_h, len);
            //@ let k_e = begin_lifetime();
            //@ share_VecDeque(k_e, self);
            //@ open VecDeque_share_(k_e, t, self, alloc_id, buf_ptr, new_cap, fin_h, len);
            //@ open_frac_borrow(k_e, VecDeque_frac_borrow_content(self, fin_h, len), 1/2);
            //@ open [?fhe]VecDeque_frac_borrow_content::<T, A>(self, fin_h, len)();
            //@ let h_ref_e = precreate_ref(&(*self).head);
            //@ init_ref_readonly(h_ref_e, 1/2);
            let head_lt_cap = unsafe { self.head.lt_usize__VeriFast_wrapper({
                //@ let self_ref_e1 = precreate_ref(self);
                //@ init_ref_VecDeque_k(k_e, self_ref_e1);
                //@ open_frac_borrow(k_e, ref_initialized_(self_ref_e1), 1/4);
                //@ open [?fe1]ref_initialized_::<VecDeque<T, A>>(self_ref_e1)();
                let c_e1 = self.capacity();
                //@ close [fe1]ref_initialized_::<VecDeque<T, A>>(self_ref_e1)();
                //@ close_frac_borrow(fe1, ref_initialized_(self_ref_e1));
                c_e1
            }) };
            //@ end_ref_readonly(h_ref_e);
            //@ close [fhe]VecDeque_frac_borrow_content::<T, A>(self, fin_h, len)();
            //@ close_frac_borrow(fhe, VecDeque_frac_borrow_content(self, fin_h, len));
            if !head_lt_cap {
                //@ let self_ref_e2 = precreate_ref(self);
                //@ init_ref_VecDeque_k(k_e, self_ref_e2);
                //@ open_frac_borrow(k_e, ref_initialized_(self_ref_e2), 1/2);
                //@ open [?fe2]ref_initialized_::<VecDeque<T, A>>(self_ref_e2)();
                let c_e2 = self.capacity();
                //@ close [fe2]ref_initialized_::<VecDeque<T, A>>(self_ref_e2)();
                //@ close_frac_borrow(fe2, ref_initialized_(self_ref_e2));
                if !(c_e2 == 0) {
                    unsafe { core::hint::unreachable_unchecked(); }
                }
            }
            //@ end_lifetime(k_e);
            //@ end_share_VecDeque(self);
        }
    }

    /// Creates an iterator which uses a closure to determine if an element in the range should be removed.
    ///
    /// If the closure returns `true`, the element is removed from the deque and yielded. If the closure
    /// returns `false`, or panics, the element remains in the deque and will not be yielded.
    ///
    /// Only elements that fall in the provided range are considered for extraction, but any elements
    /// after the range will still have to be moved if any element has been extracted.
    ///
    /// If the returned `ExtractIf` is not exhausted, e.g. because it is dropped without iterating
    /// or the iteration short-circuits, then the remaining elements will be retained.
    /// Use `extract_if().for_each(drop)` if you do not need the returned iterator,
    /// or [`retain_mut`] with a negated predicate if you also do not need to restrict the range.
    ///
    /// [`retain_mut`]: VecDeque::retain_mut
    ///
    /// Using this method is equivalent to the following code:
    ///
    /// ```
    /// #![feature(vec_deque_extract_if)]
    /// # use std::collections::VecDeque;
    /// # let some_predicate = |x: &mut i32| { *x % 2 == 1 };
    /// # let mut deq: VecDeque<_> = (0..10).collect();
    /// # let mut deq2 = deq.clone();
    /// # let range = 1..5;
    /// let mut i = range.start;
    /// let end_items = deq.len() - range.end;
    /// # let mut extracted = vec![];
    ///
    /// while i < deq.len() - end_items {
    ///     if some_predicate(&mut deq[i]) {
    ///         let val = deq.remove(i).unwrap();
    ///         // your code here
    /// #         extracted.push(val);
    ///     } else {
    ///         i += 1;
    ///     }
    /// }
    ///
    /// # let extracted2: Vec<_> = deq2.extract_if(range, some_predicate).collect();
    /// # assert_eq!(deq, deq2);
    /// # assert_eq!(extracted, extracted2);
    /// ```
    ///
    /// But `extract_if` is easier to use. `extract_if` is also more efficient,
    /// because it can backshift the elements of the array in bulk.
    ///
    /// The iterator also lets you mutate the value of each element in the
    /// closure, regardless of whether you choose to keep or remove it.
    ///
    /// # Panics
    ///
    /// If `range` is out of bounds.
    ///
    /// # Examples
    ///
    /// Splitting a deque into even and odd values, reusing the original deque:
    ///
    /// ```
    /// #![feature(vec_deque_extract_if)]
    /// use std::collections::VecDeque;
    ///
    /// let mut numbers = VecDeque::from([1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15]);
    ///
    /// let evens = numbers.extract_if(.., |x| *x % 2 == 0).collect::<VecDeque<_>>();
    /// let odds = numbers;
    ///
    /// assert_eq!(evens, VecDeque::from([2, 4, 6, 8, 14]));
    /// assert_eq!(odds, VecDeque::from([1, 3, 5, 9, 11, 13, 15]));
    /// ```
    ///
    /// Using the range argument to only process a part of the deque:
    ///
    /// ```
    /// #![feature(vec_deque_extract_if)]
    /// use std::collections::VecDeque;
    ///
    /// let mut items = VecDeque::from([0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 2]);
    /// let ones = items.extract_if(7.., |x| *x == 1).collect::<VecDeque<_>>();
    /// assert_eq!(items, VecDeque::from([0, 0, 0, 0, 0, 0, 0, 2, 2, 2]));
    /// assert_eq!(ones.len(), 3);
    /// ```
    #[unstable(feature = "vec_deque_extract_if", issue = "147750")]
    pub fn extract_if<F, R>(&mut self, range: R, filter: F) -> ExtractIf<'_, T, F, A>
    where
        F: FnMut(&mut T) -> bool,
        R: RangeBounds<usize>,
    {
        ExtractIf::new(self, filter, range)
    }
}

impl<T> VecDeque<T> {
    /// Creates an empty deque.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<u32> = VecDeque::new();
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_deque_new", since = "1.68.0")]
    #[must_use]
    pub const fn new() -> VecDeque<T> {
        // FIXME(const-hack): This should just be `VecDeque::new_in(Global)` once that hits stable.
        VecDeque { head: WrappedIndex::zero(), len: 0, buf: RawVec::new() }
    }

    /// Creates an empty deque with space for at least `capacity` elements.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<i32> = VecDeque::with_capacity(10);
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[must_use]
    pub fn with_capacity(capacity: usize) -> VecDeque<T> {
        Self::with_capacity_in(capacity, Global)
    }

    /// Creates an empty deque with space for at least `capacity` elements.
    ///
    /// # Errors
    ///
    /// Returns an error if the capacity exceeds `isize::MAX` _bytes_,
    /// or if the allocator reports allocation failure.
    ///
    /// # Examples
    ///
    /// ```
    /// # #![feature(try_with_capacity)]
    /// # #[allow(unused)]
    /// # fn example() -> Result<(), std::collections::TryReserveError> {
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<u32> = VecDeque::try_with_capacity(10)?;
    /// # Ok(()) }
    /// ```
    #[inline]
    #[unstable(feature = "try_with_capacity", issue = "91913")]
    pub fn try_with_capacity(capacity: usize) -> Result<VecDeque<T>, TryReserveError> {
        Ok(VecDeque {
            head: WrappedIndex::zero(),
            len: 0,
            buf: RawVec::try_with_capacity_in(capacity, Global)?,
        })
    }
}

impl<T, A: Allocator> VecDeque<T, A> {
    /// Creates an empty deque.
    ///
    /// # Examples
    ///
    /// ```
    /// # #![feature(allocator_ext)]
    ///
    /// use std::collections::VecDeque;
    /// use std::alloc::Global;
    ///
    /// let deque: VecDeque<i32> = VecDeque::new_in(Global);
    /// ```
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub const fn new_in(alloc: A) -> VecDeque<T, A> {
        VecDeque { head: WrappedIndex::zero(), len: 0, buf: RawVec::new_in(alloc) }
    }

    /// Creates an empty deque with space for at least `capacity` elements.
    ///
    /// # Examples
    ///
    /// ```
    /// # #![feature(allocator_ext)]
    ///
    /// use std::collections::VecDeque;
    /// use std::alloc::Global;
    ///
    /// let deque: VecDeque<i32> = VecDeque::with_capacity_in(10, Global);
    /// ```
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn with_capacity_in(capacity: usize, alloc: A) -> VecDeque<T, A> {
        VecDeque {
            head: WrappedIndex::zero(),
            len: 0,
            buf: RawVec::with_capacity_in(capacity, alloc),
        }
    }

    /// Creates a `VecDeque` from a raw allocation, when the initialized
    /// part of that allocation forms a *contiguous* subslice thereof.
    ///
    /// For use by `vec::IntoIter::into_vecdeque`
    ///
    /// # Safety
    ///
    /// All the usual requirements on the allocated memory like in
    /// `Vec::from_raw_parts_in`, but takes a *range* of elements that are
    /// initialized rather than only supporting `0..len`.  Requires that
    /// `initialized.start` ≤ `initialized.end` ≤ `capacity`.
    /// Also, `initialized.start` < `capacity`, unless both are 0.
    #[inline]
    #[cfg(not(test))]
    pub(crate) unsafe fn from_contiguous_raw_parts_in(
        ptr: *mut T,
        initialized: Range<usize>,
        capacity: usize,
        alloc: A,
    ) -> Self
    /*@
    req thread_token(?t) &*&
        Allocator(t, alloc, ?alloc_id) &*&
        ptr as usize != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        (if capacity * std::mem::size_of::<T>() == 0 {
            true
        } else {
            Layout::new::<T>().repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
            alloc_block_in(alloc_id, ptr as *u8, allocLayout)
        }) &*&
        0 <= initialized.start &*&
        initialized.start <= initialized.end &*&
        initialized.end <= capacity &*&
        (initialized.start == 0 && capacity == 0 || initialized.start < capacity) &*&
        array_at_lft_(alloc_id.lft, ptr, initialized.start, _) &*&
        array_at_lft(alloc_id.lft, ptr + initialized.start, initialized.end - initialized.start, ?vs) &*&
        foreach(vs, own::<T>(t)) &*&
        array_at_lft_(alloc_id.lft, ptr + initialized.end, capacity - initialized.end, _);
    @*/
    /*@
    ens thread_token(t) &*&
        <VecDeque<T, A>>.own(t, result);
    @*/
    {
        if cfg!(debug_assertions) { //~allow_dead_code
            if !(initialized.start <= initialized.end) { //~allow_dead_code
                core::panicking::panic("assertion failed: initialized.start <= initialized.end"); //~allow_dead_code
            }
        }
        if cfg!(debug_assertions) { //~allow_dead_code
            if !(initialized.end <= capacity) { //~allow_dead_code
                core::panicking::panic("assertion failed: initialized.end <= capacity"); //~allow_dead_code
            }
        }
        if cfg!(debug_assertions) { //~allow_dead_code
            if !(initialized.start == 0 && capacity == 0 || initialized.start < capacity) { //~allow_dead_code
                core::panicking::panic("assertion failed: initialized.start == 0 && capacity == 0 || initialized.start < capacity"); //~allow_dead_code
            }
        }

        // SAFETY: Our safety precondition guarantees the range length won't wrap,
        // that the allocation is valid for use in `RawVec` with `alloc`,
        // and that the range contains valid elements.
        // We have `head`, `len` ≤ `cap`, since `start`, `end` ≤ `cap`.
        // Also, `head` < `cap` unless `head` = `cap` = `0`.
        let res = unsafe {
            VecDeque {
                head: WrappedIndex::from_arbitrary_number(initialized.start),
                len: usize_unchecked_sub__VeriFast_wrapper(initialized.end, initialized.start),
                buf: RawVec::from_raw_parts_in(ptr, capacity, alloc),
            }
        };
        //@ assert raw_vec::RawVec(t, _, alloc_id, ptr, ?cap_);
        /*@
        if std::mem::size_of::<T>() == 0 {
            array_at_lft__to_u8s_at_lft_::<T>(ptr + initialized.end, capacity - initialized.end);
            u8s_at_lft__to_array_at_lft_::<T>(ptr + initialized.end, usize::MAX - initialized.end);
        }
        @*/
        //@ close VecDeque_raw(t, res, alloc_id, ptr, cap_, initialized.start, initialized.end - initialized.start);
        //@ close RingBuf::<T>(alloc_id.lft, t, ptr, cap_, initialized.start, initialized.end - initialized.start);
        //@ close <VecDeque<T, A>>.own(t, res);
        res
    }

    /// Provides a reference to the element at the given index.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(3);
    /// buf.push_back(4);
    /// buf.push_back(5);
    /// buf.push_back(6);
    /// assert_eq!(buf.get(1), Some(&4));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn get(&self, index: usize) -> Option<&T> {
        if index < self.len {
            let idx = self.to_wrapped_index(index);
            // ignore-tidy-undocumented-unsafe
            unsafe { Some(&*self.ptr().add(idx.as_index())) }
        } else {
            None
        }
    }

    /// Provides a mutable reference to the element at the given index.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(3);
    /// buf.push_back(4);
    /// buf.push_back(5);
    /// buf.push_back(6);
    /// assert_eq!(buf[1], 4);
    /// if let Some(elem) = buf.get_mut(1) {
    ///     *elem = 7;
    /// }
    /// assert_eq!(buf[1], 7);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        if index < self.len {
            let idx = self.to_wrapped_index(index);
            // ignore-tidy-undocumented-unsafe
            unsafe { Some(&mut *self.ptr().add(idx.as_index())) }
        } else {
            None
        }
    }

    /// Swaps elements at indices `i` and `j`.
    ///
    /// `i` and `j` may be equal.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Panics
    ///
    /// Panics if either index is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(3);
    /// buf.push_back(4);
    /// buf.push_back(5);
    /// assert_eq!(buf, [3, 4, 5]);
    /// buf.swap(0, 2);
    /// assert_eq!(buf, [5, 4, 3]);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn swap(&mut self, i: usize, j: usize) {
        assert!(i < self.len());
        assert!(j < self.len());
        let ri = self.to_wrapped_index(i);
        let rj = self.to_wrapped_index(j);
        // ignore-tidy-undocumented-unsafe
        unsafe { ptr::swap(self.ptr().add(ri.as_index()), self.ptr().add(rj.as_index())) }
    }

    /// Returns the number of elements the deque can hold without
    /// reallocating.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let buf: VecDeque<i32> = VecDeque::with_capacity(10);
    /// assert!(buf.capacity() >= 10);
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn capacity(&self) -> usize
    //@ req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == cap;
    /*@
    safety_proof {
        open <VecDeque<T, A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
        if T::IS_ZST {
            usize::MAX
        } else {
            //@ let buf_ref = precreate_ref(&(*self).buf);
            //@ raw_vec::init_ref_RawVec_(buf_ref);
            //@ open_frac_borrow(k, ref_initialized_(buf_ref), q/2);
            //@ open [?f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
            let r = self.buf.capacity();
            //@ close [f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
            //@ close_frac_borrow(f, ref_initialized_(buf_ref));
            r
        }
    }

    /// Reserves the minimum capacity for at least `additional` more elements to be inserted in the
    /// given deque. Does nothing if the capacity is already sufficient.
    ///
    /// Note that the allocator may give the collection more space than it requests. Therefore
    /// capacity can not be relied upon to be precisely minimal. Prefer [`reserve`] if future
    /// insertions are expected.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity overflows `usize`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<i32> = [1].into();
    /// buf.reserve_exact(10);
    /// assert!(buf.capacity() >= 11);
    /// ```
    ///
    /// [`reserve`]: VecDeque::reserve
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn reserve_exact(&mut self, additional: usize) {
        let new_cap = self.len.checked_add(additional).expect("capacity overflow");
        let old_cap = self.capacity();

        if new_cap > old_cap {
            self.buf.reserve_exact(self.len, additional);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.handle_capacity_increase(old_cap);
            }
        }
    }

    /// Reserves capacity for at least `additional` more elements to be inserted in the given
    /// deque. The collection may reserve more space to speculatively avoid frequent reallocations.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity overflows `usize`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<i32> = [1].into();
    /// buf.reserve(10);
    /// assert!(buf.capacity() >= 11);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[cfg_attr(not(test), rustc_diagnostic_item = "vecdeque_reserve")]
    pub fn reserve(&mut self, additional: usize) {
        let new_cap = self.len.checked_add(additional).expect("capacity overflow");
        let old_cap = self.capacity();

        if new_cap > old_cap {
            // we don't need to reserve_exact(), as the size doesn't have
            // to be a power of 2.
            self.buf.reserve(self.len, additional);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.handle_capacity_increase(old_cap);
            }
        }
    }

    /// Tries to reserve the minimum capacity for at least `additional` more elements to
    /// be inserted in the given deque. After calling `try_reserve_exact`,
    /// capacity will be greater than or equal to `self.len() + additional` if
    /// it returns `Ok(())`. Does nothing if the capacity is already sufficient.
    ///
    /// Note that the allocator may give the collection more space than it
    /// requests. Therefore, capacity can not be relied upon to be precisely
    /// minimal. Prefer [`try_reserve`] if future insertions are expected.
    ///
    /// [`try_reserve`]: VecDeque::try_reserve
    ///
    /// # Errors
    ///
    /// If the capacity overflows `usize`, or the allocator reports a failure, then an error
    /// is returned.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::TryReserveError;
    /// use std::collections::VecDeque;
    ///
    /// fn process_data(data: &[u32]) -> Result<VecDeque<u32>, TryReserveError> {
    ///     let mut output = VecDeque::new();
    ///
    ///     // Pre-reserve the memory, exiting if we can't
    ///     output.try_reserve_exact(data.len())?;
    ///
    ///     // Now we know this can't OOM(Out-Of-Memory) in the middle of our complex work
    ///     output.extend(data.iter().map(|&val| {
    ///         val * 2 + 5 // very complicated
    ///     }));
    ///
    ///     Ok(output)
    /// }
    /// # process_data(&[1, 2, 3]).expect("reserving capacity for 12 bytes should never fail");
    /// ```
    #[stable(feature = "try_reserve", since = "1.57.0")]
    pub fn try_reserve_exact(&mut self, additional: usize) -> Result<(), TryReserveError> {
        let new_cap =
            self.len.checked_add(additional).ok_or(TryReserveErrorKind::CapacityOverflow)?;
        let old_cap = self.capacity();

        if new_cap > old_cap {
            self.buf.try_reserve_exact(self.len, additional)?;
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.handle_capacity_increase(old_cap);
            }
        }
        Ok(())
    }

    /// Tries to reserve capacity for at least `additional` more elements to be inserted
    /// in the given deque. The collection may reserve more space to speculatively avoid
    /// frequent reallocations. After calling `try_reserve`, capacity will be
    /// greater than or equal to `self.len() + additional` if it returns
    /// `Ok(())`. Does nothing if capacity is already sufficient. This method
    /// preserves the contents even if an error occurs.
    ///
    /// # Errors
    ///
    /// If the capacity overflows `usize`, or the allocator reports a failure, then an error
    /// is returned.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::TryReserveError;
    /// use std::collections::VecDeque;
    ///
    /// fn process_data(data: &[u32]) -> Result<VecDeque<u32>, TryReserveError> {
    ///     let mut output = VecDeque::new();
    ///
    ///     // Pre-reserve the memory, exiting if we can't
    ///     output.try_reserve(data.len())?;
    ///
    ///     // Now we know this can't OOM in the middle of our complex work
    ///     output.extend(data.iter().map(|&val| {
    ///         val * 2 + 5 // very complicated
    ///     }));
    ///
    ///     Ok(output)
    /// }
    /// # process_data(&[1, 2, 3]).expect("reserving capacity for 12 bytes should never fail");
    /// ```
    #[stable(feature = "try_reserve", since = "1.57.0")]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), TryReserveError> {
        let new_cap =
            self.len.checked_add(additional).ok_or(TryReserveErrorKind::CapacityOverflow)?;
        let old_cap = self.capacity();

        if new_cap > old_cap {
            self.buf.try_reserve(self.len, additional)?;
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.handle_capacity_increase(old_cap);
            }
        }
        Ok(())
    }

    /// Shrinks the capacity of the deque as much as possible.
    ///
    /// It will drop down as close as possible to the length but the allocator may still inform the
    /// deque that there is space for a few more elements.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::with_capacity(15);
    /// buf.extend(0..4);
    /// assert_eq!(buf.capacity(), 15);
    /// buf.shrink_to_fit();
    /// assert!(buf.capacity() >= 4);
    /// ```
    #[stable(feature = "deque_extras_15", since = "1.5.0")]
    pub fn shrink_to_fit(&mut self) {
        self.shrink_to(0);
    }

    /// Shrinks the capacity of the deque with a lower bound.
    ///
    /// The capacity will remain at least as large as both the length
    /// and the supplied value.
    ///
    /// If the current capacity is less than the lower limit, this is a no-op.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::with_capacity(15);
    /// buf.extend(0..4);
    /// assert_eq!(buf.capacity(), 15);
    /// buf.shrink_to(6);
    /// assert!(buf.capacity() >= 6);
    /// buf.shrink_to(0);
    /// assert!(buf.capacity() >= 4);
    /// ```
    #[stable(feature = "shrink_to", since = "1.56.0")]
    pub fn shrink_to(&mut self, min_capacity: usize) {
        let target_cap = min_capacity.max(self.len);

        // never shrink ZSTs
        if T::IS_ZST || self.capacity() <= target_cap {
            return;
        }

        // There are three cases of interest:
        //   All elements are out of desired bounds
        //   Elements are contiguous, and tail is out of desired bounds
        //   Elements are discontiguous
        //
        // At all other times, element positions are unaffected.

        // `head` and `len` are at most `isize::MAX` and `target_cap < self.capacity()`, so nothing can
        // overflow.
        let tail_outside = (target_cap + 1..=self.capacity()).contains(&(self.head + self.len));
        // Used in the drop guard below.
        let old_head = self.head;

        if self.len == 0 {
            self.head = WrappedIndex::zero();
        } else if self.head.as_index() >= target_cap && tail_outside {
            // Head and tail are both out of bounds, so copy all of them to the front.
            //
            //  H := head
            //  L := last element
            //                    H           L
            //   [. . . . . . . . o o o o o o o . ]
            //    H           L
            //   [o o o o o o o . ]
            //
            // SAFETY: `self.head >= target_cap >= self.len`, therefore these accesses
            // do not overlap.
            unsafe {
                self.copy_nonoverlapping(self.head, WrappedIndex::zero(), self.len);
            }
            self.head = WrappedIndex::zero();
        } else if self.head < target_cap && tail_outside {
            // Head is in bounds, tail is out of bounds.
            // Copy the overflowing part to the beginning of the
            // buffer. This won't overlap because `target_cap >= self.len`.
            //
            //  H := head
            //  L := last element
            //          H           L
            //   [. . . o o o o o o o . . . . . . ]
            //      L   H
            //   [o o . o o o o o ]
            let len = self.head + self.len - target_cap;
            // SAFETY: head is < target_cap, so the index is wrapped
            unsafe {
                self.copy_nonoverlapping(
                    WrappedIndex::from_arbitrary_number(target_cap),
                    WrappedIndex::zero(),
                    len,
                );
            }
        } else if !self.is_contiguous() {
            // The head slice is at least partially out of bounds, tail is in bounds.
            // Copy the head backwards so it lines up with the target capacity.
            // This won't overlap because `target_cap >= self.len`.
            //
            //  H := head
            //  L := last element
            //            L                   H
            //   [o o o o o . . . . . . . . . o o ]
            //            L   H
            //   [o o o o o . o o ]
            let head_len = self.capacity() - self.head.as_index();

            // head_len is at least one, so new_head will be < target_cap
            let new_head = WrappedIndex::from_arbitrary_number(target_cap - head_len);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                // can't use `copy_nonoverlapping()` here because the new and old
                // regions for the head might overlap.
                self.copy(self.head, new_head, head_len);
            }
            self.head = new_head;
        }

        struct Guard<'a, T, A: Allocator> {
            deque: &'a mut VecDeque<T, A>,
            old_head: WrappedIndex,
            target_cap: usize,
        }

        impl<T, A: Allocator> Drop for Guard<'_, T, A> {
            #[cold]
            fn drop(&mut self) {
                // SAFETY: This is only called if `buf.shrink_to_fit` unwinds,
                // which is the only time it's safe to call `abort_shrink`.
                unsafe { self.deque.abort_shrink(self.old_head, self.target_cap) }
            }
        }

        let guard = Guard { deque: self, old_head, target_cap };

        guard.deque.buf.shrink_to_fit(target_cap);

        // Don't drop the guard if we didn't unwind.
        mem::forget(guard);

        debug_assert!(self.head < self.capacity() || self.capacity() == 0);
        debug_assert!(self.len <= self.capacity());
    }

    /// Reverts the deque back into a consistent state in case `shrink_to` failed.
    /// This is necessary to prevent UB if the backing allocator returns an error
    /// from `shrink` and `handle_alloc_error` subsequently unwinds (see #123369).
    ///
    /// `old_head` refers to the head index before `shrink_to` was called. `target_cap`
    /// is the capacity that it was trying to shrink to.
    unsafe fn abort_shrink(&mut self, old_head: WrappedIndex, target_cap: usize)
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*& VecDeque_raw(t, self0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len) &*&
        0 <= target_cap &*& len <= target_cap &*& target_cap <= cap &*&
        (if target_cap == 0 { head == 0 } else { head < target_cap }) &*&
        (if head <= target_cap - len { true } else { old_head.0 == cap - (target_cap - head) }) &*&
        RingBuf::<T>(alloc_id.lft, t, buf_ptr, target_cap, head, len) &*&
        array_at_lft_::<T>(alloc_id.lft, buf_ptr + target_cap, cap - target_cap, _);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& VecDeque_raw(t, self1, alloc_id, buf_ptr, cap, ?final_head, len) &*&
        RingBuf::<T>(alloc_id.lft, t, buf_ptr, cap, final_head, len);
    @*/
    {
        //@ VecDeque_raw_inv2();
        // Moral equivalent of self.head + self.len <= target_cap. Won't overflow
        // because `self.len <= target_cap`.
        //@ open_points_to(self);
        //@ let h_ref = precreate_ref(&(*self).head);
        //@ init_ref_readonly(h_ref, 1/2);
        let is_contig = unsafe { self.head.le_usize__VeriFast_wrapper(target_cap - self.len) };
        //@ end_ref_readonly(h_ref);
        //@ close_points_to(self);
        if is_contig {
            // The deque's buffer is contiguous, so no need to copy anything around.
            //@ open RingBuf::<T>(alloc_id.lft, t, buf_ptr, target_cap, head, len);
            //@ close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr, head);
            //@ ptr_add_assoc::<T>(buf_ptr, head + len, target_cap - head - len);
            //@ array_at_lft__join::<T>(buf_ptr + head + len);
            //@ open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr, head);
            //@ close RingBuf::<T>(alloc_id.lft, t, buf_ptr, cap, head, len);
            return;
        }

        //@ open_points_to(self);
        // `shrink_to` already copied the head to fit into the new capacity, so this won't overflow.
        let head_len = target_cap - self.head.as_index();
        // `self.head > target_cap - self.len` => `self.len > target_cap - self.head =: head_len` so this must be positive.
        let tail_len = self.len - head_len;
        //@ close_points_to(self);

        //@ let k_as = begin_lifetime();
        //@ share_VecDeque(k_as, self);
        //@ let self_ref_as = precreate_ref(self);
        //@ init_ref_VecDeque_(self_ref_as);
        //@ open_frac_borrow(k_as, ref_initialized_(self_ref_as), 1/2);
        //@ open [?fas]ref_initialized_::<VecDeque<T, A>>(self_ref_as)();
        let cap_now = self.capacity();
        //@ close [fas]ref_initialized_::<VecDeque<T, A>>(self_ref_as)();
        //@ close_frac_borrow(fas, ref_initialized_(self_ref_as));
        //@ end_lifetime(k_as);
        //@ end_share_VecDeque(self);
        //@ VecDeque_raw_inv2();
        if tail_len <= usize_min__VeriFast_wrapper(head_len, cap_now - target_cap) {
            // There's enough spare capacity to copy the tail to the back (because `tail_len < self.capacity() - target_cap`),
            // and copying the tail should be cheaper than copying the head (because `tail_len <= head_len`).
            //@ open RingBuf::<T>(alloc_id.lft, t, buf_ptr, target_cap, head, len);
            //@ assert array_at_lft::<T>(alloc_id.lft, buf_ptr + head, head_len, ?front);
            //@ close ParkedArrayAtLft::<T>(alloc_id.lft, buf_ptr + head, head_len, front);
            //@ close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + tail_len, target_cap - len);
            //@ array_at_lft__split::<T>(buf_ptr + target_cap, tail_len);
            //@ ptr_add_assoc::<T>(buf_ptr, target_cap, tail_len);
            //@ close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + target_cap + tail_len, cap - target_cap - tail_len);
            // SAFETY: The old tail and the new tail can't overlap because the head slice lies
            // between them. The head slice ends at `target_cap`, so that's where we copy to.
            unsafe {
                self.copy_nonoverlapping(
                    WrappedIndex::zero(),
                    WrappedIndex::from_arbitrary_number(target_cap),
                    tail_len,
                );
            }
            //@ open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + tail_len, target_cap - len);
            //@ array_at_lft__join::<T>(buf_ptr);
            //@ assert array_at_lft::<T>(alloc_id.lft, buf_ptr + target_cap, tail_len, ?back);
            //@ open ParkedArrayAtLft::<T>(alloc_id.lft, buf_ptr + head, head_len, front);
            //@ ptr_add_assoc::<T>(buf_ptr, head, head_len);
            //@ array_at_lft_join_exact::<T>(alloc_id.lft, buf_ptr + head, head_len, front, tail_len, back);
            //@ foreach_append(front, back);
            //@ open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + target_cap + tail_len, cap - target_cap - tail_len);
            //@ close RingBuf::<T>(alloc_id.lft, t, buf_ptr, cap, head, len);
        } else {
            // Either there's not enough spare capacity to make the deque contiguous, or the head is shorter than the tail
            // (and therefore hopefully cheaper to copy).
            //@ open RingBuf::<T>(alloc_id.lft, t, buf_ptr, target_cap, head, len);
            //@ assert array_at_lft::<T>(alloc_id.lft, buf_ptr, tail_len, ?back);
            //@ close ParkedArrayAtLft::<T>(alloc_id.lft, buf_ptr, tail_len, back);
            //@ assert array_at_lft::<T>(alloc_id.lft, buf_ptr + head, head_len, ?front);
            //@ close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + tail_len, target_cap - len);
            //@ ptr_add_assoc::<T>(buf_ptr, head, head_len);
            /*@
            {
                if old_head.0 == head {
                    open array_at_lft_::<T>(alloc_id.lft, buf_ptr + target_cap, 0, _);
                } else if target_cap <= old_head.0 {
                    array_at_lft__split::<T>(buf_ptr + target_cap, old_head.0 - target_cap);
                    ptr_add_assoc::<T>(buf_ptr, target_cap, old_head.0 - target_cap);
                    close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + target_cap, old_head.0 - target_cap);
                    close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + old_head.0, head_len);
                } else {
                    close ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + target_cap, old_head.0 - head);
                }
                array_at_lft_to_array_at_lft_::<T>(buf_ptr + head);
                close CopySrcDst_::<T>(alloc_id.lft, buf_ptr, head, old_head.0, head_len, map(some, front));
            }
            @*/
            // ignore-tidy-undocumented-unsafe
            unsafe {
                // The old and the new head slice can overlap, so we can't use `copy_nonoverlapping` here.
                self.copy(
                    {
                        //@ open_points_to(self);
                        let h = self.head;
                        //@ close_points_to(self);
                        h
                    },
                    old_head,
                    head_len,
                );
                //@ open CopyResult_::<T>(alloc_id.lft, buf_ptr, head, old_head.0, head_len, map(some, front));
                //@ array_at_lft__to_array_at_lft::<T>(buf_ptr + old_head.0, front);
                /*@
                {
                    open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + tail_len, target_cap - len);
                    if old_head.0 != head {
                        if target_cap <= old_head.0 {
                            open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + head, head_len);
                            open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + target_cap, old_head.0 - target_cap);
                            array_at_lft__join::<T>(buf_ptr + head);
                        } else {
                            open ParkedArrayAtLft_::<T>(alloc_id.lft, buf_ptr + head, old_head.0 - head);
                        }
                        ptr_add_assoc::<T>(buf_ptr, tail_len, target_cap - len);
                        array_at_lft__join::<T>(buf_ptr + tail_len);
                    }
                    open ParkedArrayAtLft::<T>(alloc_id.lft, buf_ptr, tail_len, back);
                }
                @*/
                //@ assert *self |-> ?self_c1;
                //@ open VecDeque_raw(t, self_c1, alloc_id, buf_ptr, cap, head, len);
                //@ open_points_to(self);
                self.head = old_head;
                //@ close_points_to(self);
                //@ assert *self |-> ?self_c2;
                //@ close VecDeque_raw(t, self_c2, alloc_id, buf_ptr, cap, old_head.0, len);
                //@ close RingBuf::<T>(alloc_id.lft, t, buf_ptr, cap, old_head.0, len);
            }
        }
    }

    /// Shortens the deque, keeping the first `len` elements and dropping
    /// the rest.
    ///
    /// If `len` is greater or equal to the deque's current length, this has
    /// no effect.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(5);
    /// buf.push_back(10);
    /// buf.push_back(15);
    /// assert_eq!(buf, [5, 10, 15]);
    /// buf.truncate(1);
    /// assert_eq!(buf, [5]);
    /// ```
    #[doc(alias = "retain_front")]
    #[stable(feature = "deque_extras", since = "1.16.0")]
    pub fn truncate(&mut self, len: usize) {
        if len >= self.len {
            return;
        }

        let (front, back) = self.as_mut_slices();

        // SAFETY:
        // * Any slice passed to `drop_in_place` is valid; the second case has
        //   `len <= front.len()` and returning on `len >= self.len()` ensures
        //   `begin < back.len()` in the first case
        // * The head of the VecDeque is moved before calling `drop_in_place`,
        //   so no value is dropped twice if `drop_in_place` panics
        unsafe {
            if len > front.len() {
                let begin = len - front.len();
                let drop_back = back.get_unchecked_mut(begin..) as *mut _;
                self.len = len;
                ptr::drop_in_place(drop_back);
            } else {
                let drop_back = back as *mut _;
                let drop_front = front.get_unchecked_mut(len..) as *mut _;
                self.len = len;

                // Make sure the second half is dropped even when a destructor
                // in the first one panics.
                let _back_dropper = Dropper(&mut *drop_back);
                ptr::drop_in_place(drop_front);
            }
        }
    }

    /// Shortens the deque, keeping the last `len` elements and dropping
    /// the rest.
    ///
    /// If `len` is greater or equal to the deque's current length, this has
    /// no effect.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_front(5);
    /// buf.push_front(10);
    /// buf.push_front(15);
    /// assert_eq!(buf, [15, 10, 5]);
    /// assert_eq!(buf.as_slices(), (&[15, 10, 5][..], &[][..]));
    /// buf.retain_back(1);
    /// assert_eq!(buf.as_slices(), (&[5][..], &[][..]));
    /// ```
    #[doc(alias = "truncate_front")]
    #[stable(feature = "vec_deque_truncate_front", since = "1.99.0")]
    pub fn retain_back(&mut self, len: usize) {
        if len >= self.len {
            // No action is taken
            return;
        }

        let (front, back) = self.as_mut_slices();

        // ignore-tidy-undocumented-unsafe
        unsafe {
            if len > back.len() {
                // The 'back' slice remains unchanged.
                // front.len() + back.len() == self.len, so 'end' is non-negative
                // and end < front.len()
                let end = front.len() - (len - back.len());
                let drop_front = front.get_unchecked_mut(..end) as *mut _;
                self.head = self.head.add(end);
                self.len = len;
                ptr::drop_in_place(drop_front);
            } else {
                let drop_front = front as *mut _;
                // 'end' is non-negative by the condition above
                let end = back.len() - len;
                let drop_back = back.get_unchecked_mut(..end) as *mut _;
                self.head = self.to_wrapped_index(self.len - len);
                self.len = len;

                // Make sure the second half is dropped even when a destructor
                // in the first one panics.
                let _back_dropper = Dropper(&mut *drop_back);
                ptr::drop_in_place(drop_front);
            }
        }
    }

    /// Shortens the deque to the elements within `range`, dropping the rest.
    ///
    /// # Panics
    ///
    /// Panics if the starting point is greater than the end point or if
    /// the end point is greater than the length of the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// # #![feature(vec_deque_retain_range)]
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<_> = (0..6).collect();
    /// buf.truncate_to_range(2..5);
    /// assert_eq!(buf, [2, 3, 4]);
    /// ```
    #[unstable(feature = "vec_deque_retain_range", issue = "156215")]
    pub fn truncate_to_range<R>(&mut self, range: R)
    where
        R: RangeBounds<usize>,
    {
        let Range { start, end } = slice::range(range, ..self.len);

        if start == 0 && end == self.len {
            return;
        } else if start == end {
            self.clear();
            return;
        } else if start == 0 {
            self.truncate(end);
            return;
        } else if end == self.len {
            self.retain_back(self.len - start);
            return;
        }

        // Both the dropped prefix [0..start) and the dropped suffix [end..self.len) are
        // non-empty.  Plan up to three physical slices to drop, then update head/len, then
        // drop.  Only one of the dropped prefix or dropped suffix can cross between slices.
        let (front, back) = self.as_mut_slices();
        let flen = front.len();
        let blen = back.len();
        let fptr = front.as_mut_ptr();
        let bptr = back.as_mut_ptr();

        // ignore-tidy-undocumented-unsafe
        unsafe {
            let (drop_a, drop_b, drop_c) = if end <= flen {
                // Kept range lies in `front`.  The dropped suffix is the rest of `front`
                // plus all of `back`.
                let pre = ptr::slice_from_raw_parts_mut(fptr, start);
                let mid = ptr::slice_from_raw_parts_mut(fptr.add(end), flen - end);
                (pre, mid, Some(back as *mut [T]))
            } else if start >= flen {
                // Kept range lies in `back`.  The dropped prefix is all of `front` plus the
                // start of `back`.
                let mid = ptr::slice_from_raw_parts_mut(bptr, start - flen);
                let suf = ptr::slice_from_raw_parts_mut(bptr.add(end - flen), blen - (end - flen));
                (front as *mut [T], mid, Some(suf))
            } else {
                // Kept range straddles the boundary.  The dropped prefix is in `front`, the
                // dropped suffix is in `back`.  Only two regions to drop.
                let pre = ptr::slice_from_raw_parts_mut(fptr, start);
                let suf = ptr::slice_from_raw_parts_mut(bptr.add(end - flen), blen - (end - flen));
                (pre, suf, None)
            };

            // Set these once only, then drop.  If we called truncate + retain_back, a panic in
            // a destructor could leave this truncation in a half completed state.
            self.head = self.to_wrapped_index(start);
            self.len = end - start;

            match drop_c {
                Some(c) => {
                    let _g_a = Dropper(&mut *drop_a);
                    let _g_b = Dropper(&mut *drop_b);
                    ptr::drop_in_place(c);
                }
                None => {
                    let _g_a = Dropper(&mut *drop_a);
                    ptr::drop_in_place(drop_b);
                }
            }
        }
    }

    /// Returns a reference to the underlying allocator.
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn allocator(&self) -> &A {
        self.buf.allocator()
    }

    /// Returns a front-to-back iterator.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(5);
    /// buf.push_back(3);
    /// buf.push_back(4);
    /// let b: &[_] = &[&5, &3, &4];
    /// let c: Vec<&i32> = buf.iter().collect();
    /// assert_eq!(&c[..], b);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[cfg_attr(not(test), rustc_diagnostic_item = "vecdeque_iter")]
    pub fn iter(&self) -> Iter<'_, T> {
        let (a, b) = self.as_slices();
        Iter::new(a.iter(), b.iter())
    }

    /// Returns a front-to-back iterator that returns mutable references.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(5);
    /// buf.push_back(3);
    /// buf.push_back(4);
    /// for num in buf.iter_mut() {
    ///     *num = *num - 2;
    /// }
    /// let b: &[_] = &[&mut 3, &mut 1, &mut 2];
    /// assert_eq!(&buf.iter_mut().collect::<Vec<&mut i32>>()[..], b);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn iter_mut(&mut self) -> IterMut<'_, T> {
        let (a, b) = self.as_mut_slices();
        IterMut::new(a.iter_mut(), b.iter_mut())
    }

    /// Returns a pair of slices which contain, in order, the contents of the
    /// deque.
    ///
    /// If [`make_contiguous`] was previously called, all elements of the
    /// deque will be in the first slice and the second slice will be empty.
    /// Otherwise, the exact split point depends on implementation details
    /// and is not guaranteed.
    ///
    /// [`make_contiguous`]: VecDeque::make_contiguous
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::new();
    ///
    /// deque.push_back(0);
    /// deque.push_back(1);
    /// deque.push_back(2);
    ///
    /// let expected = [0, 1, 2];
    /// let (front, back) = deque.as_slices();
    /// assert_eq!(&expected[..front.len()], front);
    /// assert_eq!(&expected[front.len()..], back);
    ///
    /// deque.push_front(10);
    /// deque.push_front(9);
    ///
    /// let expected = [9, 10, 0, 1, 2];
    /// let (front, back) = deque.as_slices();
    /// assert_eq!(&expected[..front.len()], front);
    /// assert_eq!(&expected[front.len()..], back);
    /// ```
    #[inline]
    #[stable(feature = "deque_extras_15", since = "1.5.0")]
    pub fn as_slices(&self) -> (&[T], &[T]) {
        let (a_range, b_range) = self.slice_ranges(.., self.len);
        // SAFETY: `slice_ranges` always returns valid ranges into
        // the physical buffer.
        unsafe { (&*self.buffer_range(a_range), &*self.buffer_range(b_range)) }
    }

    /// Returns a pair of slices which contain, in order, the contents of the
    /// deque.
    ///
    /// If [`make_contiguous`] was previously called, all elements of the
    /// deque will be in the first slice and the second slice will be empty.
    /// Otherwise, the exact split point depends on implementation details
    /// and is not guaranteed.
    ///
    /// [`make_contiguous`]: VecDeque::make_contiguous
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::new();
    ///
    /// deque.push_back(0);
    /// deque.push_back(1);
    ///
    /// deque.push_front(10);
    /// deque.push_front(9);
    ///
    /// // Since the split point is not guaranteed, we may need to update
    /// // either slice.
    /// let mut update_nth = |index: usize, val: u32| {
    ///     let (front, back) = deque.as_mut_slices();
    ///     if index > front.len() - 1 {
    ///         back[index - front.len()] = val;
    ///     } else {
    ///         front[index] = val;
    ///     }
    /// };
    ///
    /// update_nth(0, 42);
    /// update_nth(2, 24);
    ///
    /// let v: Vec<_> = deque.into();
    /// assert_eq!(v, [42, 10, 24, 1]);
    /// ```
    #[inline]
    #[stable(feature = "deque_extras_15", since = "1.5.0")]
    pub fn as_mut_slices(&mut self) -> (&mut [T], &mut [T]) {
        let (a_range, b_range) = self.slice_ranges(.., self.len);
        // SAFETY: `slice_ranges` always returns valid ranges into
        // the physical buffer.
        unsafe { (&mut *self.buffer_range(a_range), &mut *self.buffer_range(b_range)) }
    }

    /// Returns the number of elements in the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::new();
    /// assert_eq!(deque.len(), 0);
    /// deque.push_back(1);
    /// assert_eq!(deque.len(), 1);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_deque_len", since = "1.101.0")]
    #[rustc_confusables("length", "size")]
    pub const fn len(&self) -> usize
    //@ req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == len;
    /*@
    safety_proof {
        open <VecDeque<T, A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
        //@ open_frac_borrow(k, VecDeque_frac_borrow_content(self, head, len), q/2);
        //@ open [?f]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        let r = self.len;
        //@ close [f]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ close_frac_borrow(f, VecDeque_frac_borrow_content(self, head, len));
        r
    }

    /// Returns `true` if the deque is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::new();
    /// assert!(deque.is_empty());
    /// deque.push_front(1);
    /// assert!(!deque.is_empty());
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_deque_len", since = "1.101.0")]
    pub const fn is_empty(&self) -> bool
    //@ req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == (len == 0);
    /*@
    safety_proof {
        open <VecDeque<T, A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
        //@ open_frac_borrow(k, VecDeque_frac_borrow_content(self, head, len), q/2);
        //@ open [?f]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        let r = self.len == 0;
        //@ close [f]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ close_frac_borrow(f, VecDeque_frac_borrow_content(self, head, len));
        r
    }

    /// Given a range into the logical buffer of the deque, this function
    /// return two ranges into the physical buffer that correspond to
    /// the given range. The `len` parameter should usually just be `self.len`;
    /// the reason it's passed explicitly is that if the deque is wrapped in
    /// a `Drain`, then `self.len` is not actually the length of the deque.
    ///
    /// # Safety
    ///
    /// This function is always safe to call. For the resulting ranges to be valid
    /// ranges into the physical buffer, the caller must ensure that the result of
    /// calling `slice::range(range, ..len)` represents a valid range into the
    /// logical buffer, and that all elements in that range are initialized.
    fn slice_ranges<R>(&self, range: R, len: usize) -> (Range<usize>, Range<usize>)
    where
        R: RangeBounds<usize>,
    {
        let Range { start, end } = slice::range(range, ..len);
        let len = end - start;

        if len == 0 {
            (0..0, 0..0)
        } else {
            // `slice::range` guarantees that `start <= end <= len`.
            // because `len != 0`, we know that `start < end`, so `start < len`
            // and the indexing is valid.
            let wrapped_start = self.to_wrapped_index(start);

            // this subtraction can never overflow because `wrapped_start` is
            // at most `self.capacity()` (and if `self.capacity != 0`, then `wrapped_start` is strictly less
            // than `self.capacity`).
            let head_len = self.capacity() - wrapped_start.as_index();

            if head_len >= len {
                // we know that `len + wrapped_start <= self.capacity <= usize::MAX`, so this addition can't overflow
                (wrapped_start.as_index()..wrapped_start + len, 0..0)
            } else {
                // can't overflow because of the if condition
                let tail_len = len - head_len;
                (wrapped_start.as_index()..self.capacity(), 0..tail_len)
            }
        }
    }

    /// Creates an iterator that covers the specified range in the deque.
    ///
    /// # Panics
    ///
    /// Panics if the range has `start_bound > end_bound`, or, if the range is
    /// bounded on either end and past the length of the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<_> = [1, 2, 3].into();
    /// let range = deque.range(2..).copied().collect::<VecDeque<_>>();
    /// assert_eq!(range, [3]);
    ///
    /// // A full range covers all contents
    /// let all = deque.range(..);
    /// assert_eq!(all.len(), 3);
    /// ```
    #[inline]
    #[stable(feature = "deque_range", since = "1.51.0")]
    pub fn range<R>(&self, range: R) -> Iter<'_, T>
    where
        R: RangeBounds<usize>,
    {
        let (a_range, b_range) = self.slice_ranges(range, self.len);
        // SAFETY: The ranges returned by `slice_ranges`
        // are valid ranges into the physical buffer, so
        // it's ok to pass them to `buffer_range` and
        // dereference the result.
        let (a, b) = unsafe { (&*self.buffer_range(a_range), &*self.buffer_range(b_range)) };

        Iter::new(a.iter(), b.iter())
    }

    /// Creates an iterator that covers the specified mutable range in the deque.
    ///
    /// # Panics
    ///
    /// Panics if the range has `start_bound > end_bound`, or, if the range is
    /// bounded on either end and past the length of the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<_> = [1, 2, 3].into();
    /// for v in deque.range_mut(2..) {
    ///   *v *= 2;
    /// }
    /// assert_eq!(deque, [1, 2, 6]);
    ///
    /// // A full range covers all contents
    /// for v in deque.range_mut(..) {
    ///   *v *= 2;
    /// }
    /// assert_eq!(deque, [2, 4, 12]);
    /// ```
    #[inline]
    #[stable(feature = "deque_range", since = "1.51.0")]
    pub fn range_mut<R>(&mut self, range: R) -> IterMut<'_, T>
    where
        R: RangeBounds<usize>,
    {
        let (a_range, b_range) = self.slice_ranges(range, self.len);
        let (a, b) =
            // SAFETY: The ranges returned by `slice_ranges`
            // are valid ranges into the physical buffer, so
            // it's ok to pass them to `buffer_range` and
            // dereference the result.
            unsafe { (&mut *self.buffer_range(a_range), &mut *self.buffer_range(b_range)) };

        IterMut::new(a.iter_mut(), b.iter_mut())
    }

    /// Removes the specified range from the deque in bulk, returning all
    /// removed elements as an iterator. If the iterator is dropped before
    /// being fully consumed, it drops the remaining removed elements.
    ///
    /// The returned iterator keeps a mutable borrow on the queue to optimize
    /// its implementation.
    ///
    ///
    /// # Panics
    ///
    /// Panics if the range has `start_bound > end_bound`, or, if the range is
    /// bounded on either end and past the length of the deque.
    ///
    /// # Leaking
    ///
    /// If the returned iterator goes out of scope without being dropped (due to
    /// [`mem::forget`], for example), the deque may have lost and leaked
    /// elements arbitrarily, including elements outside the range.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<_> = [1, 2, 3].into();
    /// let drained = deque.drain(2..).collect::<VecDeque<_>>();
    /// assert_eq!(drained, [3]);
    /// assert_eq!(deque, [1, 2]);
    ///
    /// // A full range clears all contents, like `clear()` does
    /// deque.drain(..);
    /// assert!(deque.is_empty());
    /// ```
    #[inline]
    #[stable(feature = "drain", since = "1.6.0")]
    pub fn drain<R>(&mut self, range: R) -> Drain<'_, T, A>
    where
        R: RangeBounds<usize>,
    {
        // Memory safety
        //
        // When the Drain is first created, the source deque is shortened to
        // make sure no uninitialized or moved-from elements are accessible at
        // all if the Drain's destructor never gets to run.
        //
        // Drain will ptr::read out the values to remove.
        // When finished, the remaining data will be copied back to cover the hole,
        // and the head/tail values will be restored correctly.
        //
        let Range { start, end } = slice::range(range, ..self.len);
        let drain_start = start;
        let drain_len = end - start;

        // The deque's elements are parted into three segments:
        // * 0  -> drain_start
        // * drain_start -> drain_start+drain_len
        // * drain_start+drain_len -> self.len
        //
        // H = self.head; T = self.head+self.len; t = drain_start+drain_len; h = drain_head
        //
        // We store drain_start as self.len, and drain_len and self.len as
        // drain_len and orig_len respectively on the Drain. This also
        // truncates the effective array such that if the Drain is leaked, we
        // have forgotten about the potentially moved values after the start of
        // the drain.
        //
        //        H   h   t   T
        // [. . . o o x x o o . . .]
        //
        // "forget" about the values after the start of the drain until after
        // the drain is complete and the Drain destructor is run.

        // ignore-tidy-undocumented-unsafe
        unsafe { Drain::new(self, drain_start, drain_len) }
    }

    /// Creates a splicing iterator that replaces the specified range in the deque with the given
    /// `replace_with` iterator and yields the removed items. `replace_with` does not need to be the
    /// same length as `range`.
    ///
    /// `range` is removed even if the `Splice` iterator is not consumed before it is dropped.
    ///
    /// It is unspecified how many elements are removed from the deque if the `Splice` value is
    /// leaked.
    ///
    /// The input iterator `replace_with` is only consumed when the `Splice` value is dropped.
    ///
    /// This is optimal if:
    ///
    /// * The tail (elements in the deque after `range`) is empty,
    /// * or `replace_with` yields fewer or equal elements than `range`'s length
    /// * or the lower bound of its `size_hint()` is exact.
    ///
    /// Otherwise, a temporary vector is allocated and the tail is moved twice.
    ///
    /// # Panics
    ///
    /// Panics if the range has `start_bound > end_bound`, or, if the range is
    /// bounded on either end and past the length of the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// # #![feature(deque_extend_front)]
    /// # use std::collections::VecDeque;
    ///
    /// let mut v = VecDeque::from(vec![1, 2, 3, 4]);
    /// let new = [7, 8, 9];
    /// let u: Vec<_> = v.splice(1..3, new).collect();
    /// assert_eq!(v, [1, 7, 8, 9, 4]);
    /// assert_eq!(u, [2, 3]);
    /// ```
    ///
    /// Using `splice` to insert new items into a vector efficiently at a specific position
    /// indicated by an empty range:
    ///
    /// ```
    /// # #![feature(deque_extend_front)]
    /// # use std::collections::VecDeque;
    ///
    /// let mut v = VecDeque::from(vec![1, 5]);
    /// let new = [2, 3, 4];
    /// v.splice(1..1, new);
    /// assert_eq!(v, [1, 2, 3, 4, 5]);
    /// ```
    #[unstable(feature = "deque_extend_front", issue = "146975")]
    pub fn splice<R, I>(&mut self, range: R, replace_with: I) -> Splice<'_, I::IntoIter, A>
    where
        R: RangeBounds<usize>,
        I: IntoIterator<Item = T>,
    {
        Splice { drain: self.drain(range), replace_with: replace_with.into_iter() }
    }

    /// Clears the deque, removing all values.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::new();
    /// deque.push_back(1);
    /// deque.clear();
    /// assert!(deque.is_empty());
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[expect(clippy::manual_clear, reason = "implements clear")]
    #[inline]
    pub fn clear(&mut self) {
        self.truncate(0);
        // Not strictly necessary, but leaves things in a more consistent/predictable state.
        self.head = WrappedIndex::zero();
    }

    /// Returns `true` if the deque contains an element equal to the
    /// given value.
    ///
    /// This operation is *O*(*n*).
    ///
    /// Note that if you have a sorted `VecDeque`, [`binary_search`] may be faster.
    ///
    /// [`binary_search`]: VecDeque::binary_search
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<u32> = VecDeque::new();
    ///
    /// deque.push_back(0);
    /// deque.push_back(1);
    ///
    /// assert_eq!(deque.contains(&1), true);
    /// assert_eq!(deque.contains(&10), false);
    /// ```
    #[stable(feature = "vec_deque_contains", since = "1.12.0")]
    pub fn contains(&self, x: &T) -> bool
    where
        T: PartialEq<T>,
    {
        let (a, b) = self.as_slices();
        a.contains(x) || b.contains(x)
    }

    /// Provides a reference to the front element, or `None` if the deque is
    /// empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::new();
    /// assert_eq!(d.front(), None);
    ///
    /// d.push_back(1);
    /// d.push_back(2);
    /// assert_eq!(d.front(), Some(&1));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_confusables("first")]
    pub fn front(&self) -> Option<&T> {
        self.get(0)
    }

    /// Provides a mutable reference to the front element, or `None` if the
    /// deque is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::new();
    /// assert_eq!(d.front_mut(), None);
    ///
    /// d.push_back(1);
    /// d.push_back(2);
    /// match d.front_mut() {
    ///     Some(x) => *x = 9,
    ///     None => (),
    /// }
    /// assert_eq!(d.front(), Some(&9));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn front_mut(&mut self) -> Option<&mut T> {
        self.get_mut(0)
    }

    /// Provides a reference to the back element, or `None` if the deque is
    /// empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::new();
    /// assert_eq!(d.back(), None);
    ///
    /// d.push_back(1);
    /// d.push_back(2);
    /// assert_eq!(d.back(), Some(&2));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_confusables("last")]
    pub fn back(&self) -> Option<&T> {
        self.get(self.len.wrapping_sub(1))
    }

    /// Provides a mutable reference to the back element, or `None` if the
    /// deque is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::new();
    /// assert_eq!(d.back(), None);
    ///
    /// d.push_back(1);
    /// d.push_back(2);
    /// match d.back_mut() {
    ///     Some(x) => *x = 9,
    ///     None => (),
    /// }
    /// assert_eq!(d.back(), Some(&9));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn back_mut(&mut self) -> Option<&mut T> {
        self.get_mut(self.len.wrapping_sub(1))
    }

    /// Removes the first element and returns it, or `None` if the deque is
    /// empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::new();
    /// d.push_back(1);
    /// d.push_back(2);
    ///
    /// assert_eq!(d.pop_front(), Some(1));
    /// assert_eq!(d.pop_front(), Some(2));
    /// assert_eq!(d.pop_front(), None);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn pop_front(&mut self) -> Option<T> {
        if self.is_empty() {
            None
        } else {
            let old_head = self.head;
            self.head = self.to_wrapped_index(1);
            self.len -= 1;
            // ignore-tidy-undocumented-unsafe
            unsafe {
                core::hint::assert_unchecked(self.len < self.capacity());
                Some(self.buffer_read(old_head))
            }
        }
    }

    /// Removes the last element from the deque and returns it, or `None` if
    /// it is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// assert_eq!(buf.pop_back(), None);
    /// buf.push_back(1);
    /// buf.push_back(3);
    /// assert_eq!(buf.pop_back(), Some(3));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn pop_back(&mut self) -> Option<T> {
        if self.is_empty() {
            None
        } else {
            self.len -= 1;
            // ignore-tidy-undocumented-unsafe
            unsafe {
                core::hint::assert_unchecked(self.len < self.capacity());
                Some(self.buffer_read(self.to_wrapped_index(self.len)))
            }
        }
    }

    /// Removes and returns the first element from the deque if the predicate
    /// returns `true`, or [`None`] if the predicate returns false or the deque
    /// is empty (the predicate will not be called in that case).
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<i32> = vec![0, 1, 2, 3, 4].into();
    /// let pred = |x: &mut i32| *x % 2 == 0;
    ///
    /// assert_eq!(deque.pop_front_if(pred), Some(0));
    /// assert_eq!(deque, [1, 2, 3, 4]);
    /// assert_eq!(deque.pop_front_if(pred), None);
    /// ```
    #[stable(feature = "vec_deque_pop_if", since = "1.93.0")]
    pub fn pop_front_if(&mut self, predicate: impl FnOnce(&mut T) -> bool) -> Option<T> {
        let first = self.front_mut()?;
        if predicate(first) { self.pop_front() } else { None }
    }

    /// Removes and returns the last element from the deque if the predicate
    /// returns `true`, or [`None`] if the predicate returns false or the deque
    /// is empty (the predicate will not be called in that case).
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<i32> = vec![0, 1, 2, 3, 4].into();
    /// let pred = |x: &mut i32| *x % 2 == 0;
    ///
    /// assert_eq!(deque.pop_back_if(pred), Some(4));
    /// assert_eq!(deque, [0, 1, 2, 3]);
    /// assert_eq!(deque.pop_back_if(pred), None);
    /// ```
    #[stable(feature = "vec_deque_pop_if", since = "1.93.0")]
    pub fn pop_back_if(&mut self, predicate: impl FnOnce(&mut T) -> bool) -> Option<T> {
        let last = self.back_mut()?;
        if predicate(last) { self.pop_back() } else { None }
    }

    /// Prepends an element to the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::new();
    /// d.push_front(1);
    /// d.push_front(2);
    /// assert_eq!(d.front(), Some(&2));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn push_front(&mut self, value: T) {
        let _ = self.push_front_mut(value);
    }

    /// Prepends an element to the deque, returning a reference to it.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::from([1, 2, 3]);
    /// let x = d.push_front_mut(8);
    /// *x -= 1;
    /// assert_eq!(d.front(), Some(&7));
    /// ```
    #[stable(feature = "push_mut", since = "1.95.0")]
    #[must_use = "if you don't need a reference to the value, use `VecDeque::push_front` instead"]
    pub fn push_front_mut(&mut self, value: T) -> &mut T {
        if self.is_full() {
            self.grow();
        }

        self.head = self.wrap_sub(self.head, 1);
        self.len += 1;
        // SAFETY: We know that self.head is within range of the deque.
        unsafe { self.buffer_write(self.head, value) }
    }

    /// Appends an element to the back of the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(1);
    /// buf.push_back(3);
    /// assert_eq!(3, *buf.back().unwrap());
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_confusables("push", "put", "append")]
    pub fn push_back(&mut self, value: T) {
        let _ = self.push_back_mut(value);
    }

    /// Appends an element to the back of the deque, returning a reference to it.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::from([1, 2, 3]);
    /// let x = d.push_back_mut(9);
    /// *x += 1;
    /// assert_eq!(d.back(), Some(&10));
    /// ```
    #[stable(feature = "push_mut", since = "1.95.0")]
    #[must_use = "if you don't need a reference to the value, use `VecDeque::push_back` instead"]
    pub fn push_back_mut(&mut self, value: T) -> &mut T {
        if self.is_full() {
            self.grow();
        }

        let len = self.len;
        self.len += 1;
        // ignore-tidy-undocumented-unsafe
        unsafe { self.buffer_write(self.to_wrapped_index(len), value) }
    }

    /// Prepends all contents of the iterator to the front of the deque.
    /// The order of the contents is preserved.
    ///
    /// To get behavior like [`append`][VecDeque::append] where elements are moved
    /// from the other collection to this one, use `self.prepend(other.drain(..))`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(deque_extend_front)]
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::from([4, 5, 6]);
    /// deque.prepend([1, 2, 3]);
    /// assert_eq!(deque, [1, 2, 3, 4, 5, 6]);
    /// ```
    ///
    /// Move values between collections like [`append`][VecDeque::append] does but prepend to the front:
    ///
    /// ```
    /// #![feature(deque_extend_front)]
    /// use std::collections::VecDeque;
    ///
    /// let mut deque1 = VecDeque::from([4, 5, 6]);
    /// let mut deque2 = VecDeque::from([1, 2, 3]);
    /// deque1.prepend(deque2.drain(..));
    /// assert_eq!(deque1, [1, 2, 3, 4, 5, 6]);
    /// assert!(deque2.is_empty());
    /// ```
    #[unstable(feature = "deque_extend_front", issue = "146975")]
    #[track_caller]
    pub fn prepend<I: IntoIterator<Item = T, IntoIter: DoubleEndedIterator>>(&mut self, other: I) {
        self.extend_front(other.into_iter().rev())
    }

    /// Prepends all contents of the iterator to the front of the deque,
    /// as if [`push_front`][VecDeque::push_front] was called repeatedly with
    /// the values yielded by the iterator.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(deque_extend_front)]
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::from([4, 5, 6]);
    /// deque.extend_front([3, 2, 1]);
    /// assert_eq!(deque, [1, 2, 3, 4, 5, 6]);
    /// ```
    ///
    /// This behaves like [`push_front`][VecDeque::push_front] was called repeatedly:
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::from([4, 5, 6]);
    /// for v in [3, 2, 1] {
    ///     deque.push_front(v);
    /// }
    /// assert_eq!(deque, [1, 2, 3, 4, 5, 6]);
    /// ```
    #[unstable(feature = "deque_extend_front", issue = "146975")]
    #[track_caller]
    pub fn extend_front<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        <Self as SpecExtendFront<T, I::IntoIter>>::spec_extend_front(self, iter.into_iter());
    }

    #[inline]
    fn is_contiguous(&self) -> bool {
        // Do the calculation like this to avoid overflowing if len + head > usize::MAX
        self.head <= self.capacity() - self.len
    }

    /// Removes an element from anywhere in the deque and returns it,
    /// replacing it with the first element.
    ///
    /// This does not preserve ordering, but is *O*(1).
    ///
    /// Returns `None` if `index` is out of bounds.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// assert_eq!(buf.swap_remove_front(0), None);
    /// buf.push_back(1);
    /// buf.push_back(2);
    /// buf.push_back(3);
    /// assert_eq!(buf, [1, 2, 3]);
    ///
    /// assert_eq!(buf.swap_remove_front(2), Some(3));
    /// assert_eq!(buf, [2, 1]);
    /// ```
    #[stable(feature = "deque_extras_15", since = "1.5.0")]
    pub fn swap_remove_front(&mut self, index: usize) -> Option<T> {
        let length = self.len;
        if index < length && index != 0 {
            self.swap(index, 0);
        } else if index >= length {
            return None;
        }
        self.pop_front()
    }

    /// Removes an element from anywhere in the deque and returns it,
    /// replacing it with the last element.
    ///
    /// This does not preserve ordering, but is *O*(1).
    ///
    /// Returns `None` if `index` is out of bounds.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// assert_eq!(buf.swap_remove_back(0), None);
    /// buf.push_back(1);
    /// buf.push_back(2);
    /// buf.push_back(3);
    /// assert_eq!(buf, [1, 2, 3]);
    ///
    /// assert_eq!(buf.swap_remove_back(0), Some(1));
    /// assert_eq!(buf, [3, 2]);
    /// ```
    #[stable(feature = "deque_extras_15", since = "1.5.0")]
    pub fn swap_remove_back(&mut self, index: usize) -> Option<T> {
        let length = self.len;
        if length > 0 && index < length - 1 {
            self.swap(index, length - 1);
        } else if index >= length {
            return None;
        }
        self.pop_back()
    }

    /// Inserts an element at `index` within the deque, shifting all elements
    /// with indices greater than or equal to `index` towards the back.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Panics
    ///
    /// Panics if `index` is strictly greater than the deque's length.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut vec_deque = VecDeque::new();
    /// vec_deque.push_back('a');
    /// vec_deque.push_back('b');
    /// vec_deque.push_back('c');
    /// assert_eq!(vec_deque, &['a', 'b', 'c']);
    ///
    /// vec_deque.insert(1, 'd');
    /// assert_eq!(vec_deque, &['a', 'd', 'b', 'c']);
    ///
    /// vec_deque.insert(4, 'e');
    /// assert_eq!(vec_deque, &['a', 'd', 'b', 'c', 'e']);
    /// ```
    #[stable(feature = "deque_extras_15", since = "1.5.0")]
    pub fn insert(&mut self, index: usize, value: T) {
        let _ = self.insert_mut(index, value);
    }

    /// Inserts an element at `index` within the deque, shifting all elements
    /// with indices greater than or equal to `index` towards the back, and
    /// returning a reference to it.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Panics
    ///
    /// Panics if `index` is strictly greater than the deque's length.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut vec_deque = VecDeque::from([1, 2, 3]);
    ///
    /// let x = vec_deque.insert_mut(1, 5);
    /// *x += 7;
    /// assert_eq!(vec_deque, &[1, 12, 2, 3]);
    /// ```
    #[stable(feature = "push_mut", since = "1.95.0")]
    #[must_use = "if you don't need a reference to the value, use `VecDeque::insert` instead"]
    pub fn insert_mut(&mut self, index: usize, value: T) -> &mut T {
        assert!(index <= self.len(), "index out of bounds");

        if self.is_full() {
            self.grow();
        }

        let k = self.len - index;
        if k < index {
            // `index + 1` can't overflow, because if index was usize::MAX, then either the
            // assert would've failed, or the deque would've tried to grow past usize::MAX
            // and panicked.
            // ignore-tidy-undocumented-unsafe
            unsafe {
                // see `remove()` for explanation why this wrap_copy() call is safe.
                self.wrap_copy(self.to_wrapped_index(index), self.to_wrapped_index(index + 1), k);
                self.len += 1;
                self.buffer_write(self.to_wrapped_index(index), value)
            }
        } else {
            let old_head = self.head;
            self.head = self.wrap_sub(self.head, 1);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.wrap_copy(old_head, self.head, index);
                self.len += 1;
                self.buffer_write(self.to_wrapped_index(index), value)
            }
        }
    }

    /// Removes and returns the element at `index` from the deque.
    /// Whichever end is closer to the removal point will be moved to make
    /// room, and all the affected elements will be moved to new positions.
    /// Returns `None` if `index` is out of bounds.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back('a');
    /// buf.push_back('b');
    /// buf.push_back('c');
    /// assert_eq!(buf, ['a', 'b', 'c']);
    ///
    /// assert_eq!(buf.remove(1), Some('b'));
    /// assert_eq!(buf, ['a', 'c']);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_confusables("delete", "take")]
    pub fn remove(&mut self, index: usize) -> Option<T> {
        if self.len <= index {
            return None;
        }

        let wrapped_idx = self.to_wrapped_index(index);

        // ignore-tidy-undocumented-unsafe
        let elem = unsafe { Some(self.buffer_read(wrapped_idx)) };

        let k = self.len - index - 1;
        if k < index {
            // SAFETY: due to the nature of the if-condition, whichever wrap_copy gets called,
            // its length argument will be at most `self.len / 2`, so there can't be more than
            // one overlapping area.
            unsafe { self.wrap_copy(self.wrap_add(wrapped_idx, 1), wrapped_idx, k) };
            self.len -= 1;
        } else {
            let old_head = self.head;
            self.head = self.to_wrapped_index(1);
            // ignore-tidy-undocumented-unsafe
            unsafe { self.wrap_copy(old_head, self.head, index) };
            self.len -= 1;
        }

        elem
    }

    /// Splits the deque into two at the given index.
    ///
    /// Returns a newly allocated `VecDeque`. `self` contains elements `[0, at)`,
    /// and the returned deque contains elements `[at, len)`.
    ///
    /// Note that the capacity of `self` does not change.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Panics
    ///
    /// Panics if `at > len`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<_> = ['a', 'b', 'c'].into();
    /// let buf2 = buf.split_off(1);
    /// assert_eq!(buf, ['a']);
    /// assert_eq!(buf2, ['b', 'c']);
    /// ```
    #[inline]
    #[must_use = "use `.truncate()` if you don't need the other half"]
    #[stable(feature = "split_off", since = "1.4.0")]
    pub fn split_off(&mut self, at: usize) -> Self
    where
        A: Clone,
    {
        let len = self.len;
        assert!(at <= len, "`at` out of bounds");

        let other_len = len - at;
        let mut other = VecDeque::with_capacity_in(other_len, self.allocator().clone());

        let (first_half, second_half) = self.as_slices();
        let first_len = first_half.len();
        let second_len = second_half.len();

        // ignore-tidy-undocumented-unsafe
        unsafe {
            if at < first_len {
                // `at` lies in the first half.
                let amount_in_first = first_len - at;

                ptr::copy_nonoverlapping(first_half.as_ptr().add(at), other.ptr(), amount_in_first);

                // just take all of the second half.
                ptr::copy_nonoverlapping(
                    second_half.as_ptr(),
                    other.ptr().add(amount_in_first),
                    second_len,
                );
            } else {
                // `at` lies in the second half, need to factor in the elements we skipped
                // in the first half.
                let offset = at - first_len;
                let amount_in_second = second_len - offset;
                ptr::copy_nonoverlapping(
                    second_half.as_ptr().add(offset),
                    other.ptr(),
                    amount_in_second,
                );
            }
        }

        // Cleanup where the ends of the buffers are
        self.len = at;
        other.len = other_len;

        other
    }

    /// Moves all the elements of `other` into `self`, leaving `other` empty.
    ///
    /// # Panics
    ///
    /// Panics if the new number of elements in self overflows a `usize`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<_> = [1, 2].into();
    /// let mut buf2: VecDeque<_> = [3, 4].into();
    /// buf.append(&mut buf2);
    /// assert_eq!(buf, [1, 2, 3, 4]);
    /// assert_eq!(buf2, []);
    /// ```
    #[inline]
    #[stable(feature = "append", since = "1.4.0")]
    pub fn append(&mut self, other: &mut Self) {
        if T::IS_ZST {
            self.len = self.len.checked_add(other.len).expect("capacity overflow");
            other.len = 0;
            other.head = WrappedIndex::zero();
            return;
        }

        self.reserve(other.len);
        let (left, right) = other.as_slices();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.copy_slice(self.to_wrapped_index(self.len), left);
            // no overflow, because self.capacity() >= old_cap + left.len() >= self.len + left.len()
            self.copy_slice(self.to_wrapped_index(self.len + left.len()), right);
        }
        // SAFETY: Update pointers after copying to avoid leaving doppelganger
        // in case of panics.
        self.len += other.len;
        // Now that we own its values, forget everything in `other`.
        other.len = 0;
        other.head = WrappedIndex::zero();
    }

    /// Retains only the elements specified by the predicate.
    ///
    /// In other words, remove all elements `e` for which `f(&e)` returns false.
    /// This method operates in place, visiting each element exactly once in the
    /// original order, and preserves the order of the retained elements.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.extend(1..5);
    /// buf.retain(|&x| x % 2 == 0);
    /// assert_eq!(buf, [2, 4]);
    /// ```
    ///
    /// Because the elements are visited exactly once in the original order,
    /// external state may be used to decide which elements to keep.
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.extend(1..6);
    ///
    /// let keep = [false, true, true, false, true];
    /// let mut iter = keep.iter();
    /// buf.retain(|_| *iter.next().unwrap());
    /// assert_eq!(buf, [2, 3, 5]);
    /// ```
    #[stable(feature = "vec_deque_retain", since = "1.4.0")]
    pub fn retain<F>(&mut self, mut f: F)
    where
        F: FnMut(&T) -> bool,
    {
        self.retain_mut(|elem| f(elem));
    }

    /// Retains only the elements specified by the predicate.
    ///
    /// In other words, remove all elements `e` for which `f(&mut e)` returns false.
    /// This method operates in place, visiting each element exactly once in the
    /// original order, and preserves the order of the retained elements.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.extend(1..5);
    /// buf.retain_mut(|x| if *x % 2 == 0 {
    ///     *x += 1;
    ///     true
    /// } else {
    ///     false
    /// });
    /// assert_eq!(buf, [3, 5]);
    /// ```
    #[stable(feature = "vec_retain_mut", since = "1.61.0")]
    pub fn retain_mut<F>(&mut self, mut f: F)
    where
        F: FnMut(&mut T) -> bool,
    {
        let len = self.len;
        let mut idx = 0;
        let mut cur = 0;

        // Stage 1: All values are retained.
        while cur < len {
            if !f(&mut self[cur]) {
                cur += 1;
                break;
            }
            cur += 1;
            idx += 1;
        }
        // Stage 2: Swap retained value into current idx.
        while cur < len {
            if !f(&mut self[cur]) {
                cur += 1;
                continue;
            }

            self.swap(idx, cur);
            cur += 1;
            idx += 1;
        }
        // Stage 3: Truncate all values after idx.
        if cur != idx {
            self.truncate(idx);
        }
    }

    // Double the buffer size. This method is inline(never), so we expect it to only
    // be called in cold paths.
    // This may panic or abort
    #[inline(never)]
    fn grow(&mut self) {
        // Extend or possibly remove this assertion when valid use-cases for growing the
        // buffer without it being full emerge
        debug_assert!(self.is_full());
        let old_cap = self.capacity();
        self.buf.grow_one();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.handle_capacity_increase(old_cap);
        }
        debug_assert!(!self.is_full());
    }

    /// Modifies the deque in-place so that `len()` is equal to `new_len`,
    /// either by removing excess elements from the back or by appending
    /// elements generated by calling `generator` to the back.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(5);
    /// buf.push_back(10);
    /// buf.push_back(15);
    /// assert_eq!(buf, [5, 10, 15]);
    ///
    /// buf.resize_with(5, Default::default);
    /// assert_eq!(buf, [5, 10, 15, 0, 0]);
    ///
    /// buf.resize_with(2, || unreachable!());
    /// assert_eq!(buf, [5, 10]);
    ///
    /// let mut state = 100;
    /// buf.resize_with(5, || { state += 1; state });
    /// assert_eq!(buf, [5, 10, 101, 102, 103]);
    /// ```
    #[stable(feature = "vec_resize_with", since = "1.33.0")]
    pub fn resize_with(&mut self, new_len: usize, generator: impl FnMut() -> T) {
        let len = self.len;

        if new_len > len {
            self.extend(repeat_with(generator).take(new_len - len))
        } else {
            self.truncate(new_len);
        }
    }

    /// Rearranges the internal storage of this deque so it is one contiguous
    /// slice, which is then returned.
    ///
    /// This method does not allocate and does not change the order of the
    /// inserted elements. As it returns a mutable slice, this can be used to
    /// sort a deque.
    ///
    /// Once the internal storage is contiguous, the [`as_slices`] and
    /// [`as_mut_slices`] methods will return the entire contents of the
    /// deque in a single slice.
    ///
    /// [`as_slices`]: VecDeque::as_slices
    /// [`as_mut_slices`]: VecDeque::as_mut_slices
    ///
    /// # Examples
    ///
    /// Sorting the content of a deque.
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::with_capacity(15);
    ///
    /// buf.push_back(2);
    /// buf.push_back(1);
    /// buf.push_front(3);
    ///
    /// // sorting the deque
    /// buf.make_contiguous().sort();
    /// assert_eq!(buf.as_slices(), (&[1, 2, 3] as &[_], &[] as &[_]));
    ///
    /// // sorting it in reverse order
    /// buf.make_contiguous().sort_by(|a, b| b.cmp(a));
    /// assert_eq!(buf.as_slices(), (&[3, 2, 1] as &[_], &[] as &[_]));
    /// ```
    ///
    /// Getting immutable access to the contiguous slice.
    ///
    /// ```rust
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    ///
    /// buf.push_back(2);
    /// buf.push_back(1);
    /// buf.push_front(3);
    ///
    /// buf.make_contiguous();
    /// if let (slice, &[]) = buf.as_slices() {
    ///     // we can now be sure that `slice` contains all elements of the deque,
    ///     // while still having immutable access to `buf`.
    ///     assert_eq!(buf.len(), slice.len());
    ///     assert_eq!(slice, &[3, 2, 1] as &[_]);
    /// }
    /// ```
    #[stable(feature = "deque_make_contiguous", since = "1.48.0")]
    pub fn make_contiguous(&mut self) -> &mut [T] {
        if T::IS_ZST {
            self.head = WrappedIndex::zero();
        }

        if self.is_contiguous() {
            // ignore-tidy-undocumented-unsafe
            unsafe {
                return slice::from_raw_parts_mut(self.ptr().add(self.head.as_index()), self.len);
            }
        }

        let &mut Self { head, len, .. } = self;
        let ptr = self.ptr();
        let cap = self.capacity();

        let free = cap - len;
        let head_len = cap - head.as_index();

        // tail <= head < capacity
        // head cannot be <= capacity, because we know that VecDeque is non-empty, since it is not
        // contiguous at this point
        let tail = WrappedIndex::from_arbitrary_number(len - head_len);
        let tail_len = tail.as_index();

        if free >= head_len {
            // there is enough free space to copy the head in one go,
            // this means that we first shift the tail backwards, and then
            // copy the head to the correct position.
            //
            // from: DEFGH....ABC
            // to:   ABCDEFGH....
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.copy(
                    WrappedIndex::zero(),
                    WrappedIndex::from_arbitrary_number(head_len),
                    tail_len,
                );
                // ...DEFGH.ABC
                self.copy_nonoverlapping(head, WrappedIndex::zero(), head_len);
                // ABCDEFGH....
            }

            self.head = WrappedIndex::zero();
        } else if free >= tail_len {
            // there is enough free space to copy the tail in one go,
            // this means that we first shift the head forwards, and then
            // copy the tail to the correct position.
            //
            // from: FGH....ABCDE
            // to:   ...ABCDEFGH.
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.copy(head, tail, head_len);
                // FGHABCDE....
                self.copy_nonoverlapping(WrappedIndex::zero(), tail.add(head_len), tail_len);
                // ...ABCDEFGH.
            }

            self.head = tail;
        } else {
            // `free` is smaller than both `head_len` and `tail_len`.
            // the general algorithm for this first moves the slices
            // right next to each other and then uses `slice::rotate`
            // to rotate them into place:
            //
            // initially:   HIJK..ABCDEFG
            // step 1:      ..HIJKABCDEFG
            // step 2:      ..ABCDEFGHIJK
            //
            // or:
            //
            // initially:   FGHIJK..ABCDE
            // step 1:      FGHIJKABCDE..
            // step 2:      ABCDEFGHIJK..

            // pick the shorter of the 2 slices to reduce the amount
            // of memory that needs to be moved around.
            if head_len > tail_len {
                // tail is shorter, so:
                //  1. copy tail forwards
                //  2. rotate used part of the buffer
                //  3. update head to point to the new beginning (which is just `free`)

                // ignore-tidy-undocumented-unsafe
                unsafe {
                    // if there is no free space in the buffer, then the slices are already
                    // right next to each other and we don't need to move any memory.
                    if free != 0 {
                        // because we only move the tail forward as much as there's free space
                        // behind it, we don't overwrite any elements of the head slice, and
                        // the slices end up right next to each other.
                        self.copy(
                            WrappedIndex::zero(),
                            WrappedIndex::from_arbitrary_number(free),
                            tail_len,
                        );
                    }

                    // We just copied the tail right next to the head slice,
                    // so all of the elements in the range are initialized
                    let slice = &mut *self.buffer_range(free..self.capacity());

                    // because the deque wasn't contiguous, we know that `tail_len < self.len == slice.len()`,
                    // so this will never panic.
                    slice.rotate_left(tail_len);

                    // the used part of the buffer now is `free..self.capacity()`, so set
                    // `head` to the beginning of that range.
                    self.head = WrappedIndex::from_arbitrary_number(free);
                }
            } else {
                // head is shorter so:
                //  1. copy head backwards
                //  2. rotate used part of the buffer
                //  3. update head to point to the new beginning (which is the beginning of the buffer)

                // ignore-tidy-undocumented-unsafe
                unsafe {
                    // if there is no free space in the buffer, then the slices are already
                    // right next to each other and we don't need to move any memory.
                    if free != 0 {
                        // copy the head slice to lie right behind the tail slice.
                        self.copy(
                            self.head,
                            WrappedIndex::from_arbitrary_number(tail_len),
                            head_len,
                        );
                    }

                    // because we copied the head slice so that both slices lie right
                    // next to each other, all the elements in the range are initialized.
                    let slice = &mut *self.buffer_range(0..self.len);

                    // because the deque wasn't contiguous, we know that `head_len < self.len == slice.len()`
                    // so this will never panic.
                    slice.rotate_right(head_len);

                    // the used part of the buffer now is `0..self.len`, so set
                    // `head` to the beginning of that range.
                    self.head = WrappedIndex::zero();
                }
            }
        }

        // ignore-tidy-undocumented-unsafe
        unsafe { slice::from_raw_parts_mut(ptr.add(self.head.as_index()), self.len) }
    }

    /// Rotates the double-ended queue `n` places to the left.
    ///
    /// Equivalently,
    /// - Rotates item `n` into the first position.
    /// - Pops the first `n` items and pushes them to the end.
    /// - Rotates `len() - n` places to the right.
    ///
    /// # Panics
    ///
    /// If `n` is greater than `len()`. Note that `n == len()`
    /// does _not_ panic and is a no-op rotation.
    ///
    /// # Complexity
    ///
    /// Takes `*O*(min(n, len() - n))` time and no extra space.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<_> = (0..10).collect();
    ///
    /// buf.rotate_left(3);
    /// assert_eq!(buf, [3, 4, 5, 6, 7, 8, 9, 0, 1, 2]);
    ///
    /// for i in 1..10 {
    ///     assert_eq!(i * 3 % 10, buf[0]);
    ///     buf.rotate_left(3);
    /// }
    /// assert_eq!(buf, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
    /// ```
    #[stable(feature = "vecdeque_rotate", since = "1.36.0")]
    pub fn rotate_left(&mut self, n: usize) {
        assert!(n <= self.len());
        let k = self.len - n;
        if n <= k {
            // SAFETY: Ensured by check.
            unsafe { self.rotate_left_inner(n) }
        } else {
            // SAFETY: Ensured by check.
            unsafe { self.rotate_right_inner(k) }
        }
    }

    /// Rotates the double-ended queue `n` places to the right.
    ///
    /// Equivalently,
    /// - Rotates the first item into position `n`.
    /// - Pops the last `n` items and pushes them to the front.
    /// - Rotates `len() - n` places to the left.
    ///
    /// # Panics
    ///
    /// If `n` is greater than `len()`. Note that `n == len()`
    /// does _not_ panic and is a no-op rotation.
    ///
    /// # Complexity
    ///
    /// Takes `*O*(min(n, len() - n))` time and no extra space.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<_> = (0..10).collect();
    ///
    /// buf.rotate_right(3);
    /// assert_eq!(buf, [7, 8, 9, 0, 1, 2, 3, 4, 5, 6]);
    ///
    /// for i in 1..10 {
    ///     assert_eq!(0, buf[i * 3 % 10]);
    ///     buf.rotate_right(3);
    /// }
    /// assert_eq!(buf, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
    /// ```
    #[stable(feature = "vecdeque_rotate", since = "1.36.0")]
    pub fn rotate_right(&mut self, n: usize) {
        assert!(n <= self.len());
        let k = self.len - n;
        if n <= k {
            // SAFETY: Ensured by check.
            unsafe { self.rotate_right_inner(n) }
        } else {
            // SAFETY: Ensured by check.
            unsafe { self.rotate_left_inner(k) }
        }
    }

    // SAFETY: the following two methods require that the rotation amount
    // be less than half the length of the deque.
    //
    // `wrap_copy` requires that `min(x, capacity() - x) + copy_len <= capacity()`,
    // but then `min` is never more than half the capacity, regardless of x,
    // so it's sound to call here because we're calling with something
    // less than half the length, which is never above half the capacity.

    unsafe fn rotate_left_inner(&mut self, mid: usize)
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*& VecDeque_raw(t, self0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len) &*&
        RingBuf::<T>(alloc_id.lft, t, buf_ptr, cap, head, len) &*&
        mid * 2 <= len;
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& VecDeque_raw(t, self1, alloc_id, buf_ptr, cap, ?new_head, len) &*&
        RingBuf::<T>(alloc_id.lft, t, buf_ptr, cap, new_head, len);
    @*/
    {
        //@ VecDeque_raw_inv2();
        if cfg!(debug_assertions) { //~allow_dead_code
            let m2 = mid * 2;
            //@ let k_d = begin_lifetime();
            //@ share_VecDeque(k_d, self);
            //@ let self_ref_d = precreate_ref(self);
            //@ init_ref_VecDeque_k(k_d, self_ref_d);
            //@ open_frac_borrow(k_d, ref_initialized_(self_ref_d), 1/2);
            //@ open [?fd]ref_initialized_::<VecDeque<T, A>>(self_ref_d)();
            let l = self.len();
            //@ close [fd]ref_initialized_::<VecDeque<T, A>>(self_ref_d)();
            //@ close_frac_borrow(fd, ref_initialized_(self_ref_d));
            //@ end_lifetime(k_d);
            //@ end_share_VecDeque(self);
            //@ VecDeque_raw_inv2();
            if !(m2 <= l) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        //@ rotate_left_prep::<T>(std::mem::size_of::<T>() == 0, alloc_id.lft, t, buf_ptr, cap, head, len, mid);
        //@ assert RotateLeftCtx::<T>(std::mem::size_of::<T>() == 0, alloc_id.lft, t, buf_ptr, cap, head, len, mid, ?rl_vs);
        // SAFETY: Upheld by caller.
        unsafe {
            self.wrap_copy(
                {
                    //@ open_points_to(self);
                    let h = self.head;
                    //@ close_points_to(self);
                    h
                },
                {
                    //@ let k_tw = begin_lifetime();
                    //@ share_VecDeque(k_tw, self);
                    //@ let self_ref_tw = precreate_ref(self);
                    //@ init_ref_VecDeque_k(k_tw, self_ref_tw);
                    //@ open_frac_borrow(k_tw, ref_initialized_(self_ref_tw), 1/2);
                    //@ open [?ftw]ref_initialized_::<VecDeque<T, A>>(self_ref_tw)();
                    let w = self.to_wrapped_index({
                        //@ open VecDeque_share_(k_tw, t, self, alloc_id, buf_ptr, cap, head, len);
                        //@ open_frac_borrow(k_tw, VecDeque_frac_borrow_content(self, head, len), 1/4);
                        //@ open [?fltw]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
                        let l_val = self.len;
                        //@ close [fltw]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
                        //@ close_frac_borrow(fltw, VecDeque_frac_borrow_content(self, head, len));
                        l_val
                    });
                    //@ close [ftw]ref_initialized_::<VecDeque<T, A>>(self_ref_tw)();
                    //@ close_frac_borrow(ftw, ref_initialized_(self_ref_tw));
                    //@ end_lifetime(k_tw);
                    //@ end_share_VecDeque(self);
                    w
                },
                mid,
            );
        }
        let new_h = {
            //@ let k_nh = begin_lifetime();
            //@ share_VecDeque(k_nh, self);
            //@ let self_ref_nh = precreate_ref(self);
            //@ init_ref_VecDeque_k(k_nh, self_ref_nh);
            //@ open_frac_borrow(k_nh, ref_initialized_(self_ref_nh), 1/2);
            //@ open [?fnh]ref_initialized_::<VecDeque<T, A>>(self_ref_nh)();
            let nh = self.to_wrapped_index(mid);
            //@ close [fnh]ref_initialized_::<VecDeque<T, A>>(self_ref_nh)();
            //@ close_frac_borrow(fnh, ref_initialized_(self_ref_nh));
            //@ end_lifetime(k_nh);
            //@ end_share_VecDeque(self);
            nh
        };
        //@ assert *self |-> ?self_e1;
        //@ open VecDeque_raw(t, self_e1, alloc_id, buf_ptr, cap, head, len);
        //@ open_points_to(self);
        self.head = new_h;
        //@ close_points_to(self);
        //@ assert *self |-> ?self_e2;
        //@ close VecDeque_raw(t, self_e2, alloc_id, buf_ptr, cap, new_h.0, len);
        //@ rotate_left_finish::<T>(std::mem::size_of::<T>() == 0, alloc_id.lft, t, buf_ptr, cap, head, new_h.0, len, mid, rl_vs);
    }

    unsafe fn rotate_right_inner(&mut self, k: usize)
    /*@
    req thread_token(?t) &*&
        *self |-> ?self0 &*& VecDeque_raw(t, self0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len) &*&
        RingBuf::<T>(alloc_id.lft, t, buf_ptr, cap, head, len) &*&
        k * 2 <= len;
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& VecDeque_raw(t, self1, alloc_id, buf_ptr, cap, ?new_head, len) &*&
        RingBuf::<T>(alloc_id.lft, t, buf_ptr, cap, new_head, len);
    @*/
    {
        //@ VecDeque_raw_inv2();
        if cfg!(debug_assertions) { //~allow_dead_code
            let k2 = k * 2;
            //@ let k_d = begin_lifetime();
            //@ share_VecDeque(k_d, self);
            //@ let self_ref_d = precreate_ref(self);
            //@ init_ref_VecDeque_k(k_d, self_ref_d);
            //@ open_frac_borrow(k_d, ref_initialized_(self_ref_d), 1/2);
            //@ open [?fd]ref_initialized_::<VecDeque<T, A>>(self_ref_d)();
            let l = self.len();
            //@ close [fd]ref_initialized_::<VecDeque<T, A>>(self_ref_d)();
            //@ close_frac_borrow(fd, ref_initialized_(self_ref_d));
            //@ end_lifetime(k_d);
            //@ end_share_VecDeque(self);
            //@ VecDeque_raw_inv2();
            if !(k2 <= l) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        let new_h = {
            //@ let k_ws = begin_lifetime();
            //@ share_VecDeque(k_ws, self);
            //@ let self_ref_ws = precreate_ref(self);
            //@ init_ref_VecDeque_k(k_ws, self_ref_ws);
            //@ open_frac_borrow(k_ws, ref_initialized_(self_ref_ws), 1/2);
            //@ open [?fws]ref_initialized_::<VecDeque<T, A>>(self_ref_ws)();
            let nh = self.wrap_sub(
                {
                    //@ open VecDeque_share_(k_ws, t, self, alloc_id, buf_ptr, cap, head, len);
                    //@ open_frac_borrow(k_ws, VecDeque_frac_borrow_content(self, head, len), 1/4);
                    //@ open [?fhws]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
                    let h0 = self.head;
                    //@ close [fhws]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
                    //@ close_frac_borrow(fhws, VecDeque_frac_borrow_content(self, head, len));
                    h0
                },
                k,
            );
            //@ close [fws]ref_initialized_::<VecDeque<T, A>>(self_ref_ws)();
            //@ close_frac_borrow(fws, ref_initialized_(self_ref_ws));
            //@ end_lifetime(k_ws);
            //@ end_share_VecDeque(self);
            nh
        };
        //@ let nh_val = new_h.0;
        //@ assert *self |-> ?self_e1;
        /*@
        if std::mem::size_of::<T>() != 0 && 0 < cap {
            wrap_sub_simplify(head, k, cap);
        }
        @*/
        //@ open VecDeque_raw(t, self_e1, alloc_id, buf_ptr, cap, head, len);
        //@ open_points_to(self);
        self.head = new_h;
        //@ close_points_to(self);
        //@ assert *self |-> ?self_e2;
        //@ close VecDeque_raw(t, self_e2, alloc_id, buf_ptr, cap, nh_val, len);
        //@ VecDeque_raw_inv2();
        //@ rotate_right_prep::<T>(std::mem::size_of::<T>() == 0, alloc_id.lft, t, buf_ptr, cap, head, nh_val, len, k);
        //@ assert RotateRightCtx::<T>(std::mem::size_of::<T>() == 0, alloc_id.lft, t, buf_ptr, cap, head, nh_val, len, k, ?rr_vs);
        // SAFETY: Upheld by caller.
        unsafe {
            self.wrap_copy(
                {
                    //@ let k_tw = begin_lifetime();
                    //@ share_VecDeque(k_tw, self);
                    //@ let self_ref_tw = precreate_ref(self);
                    //@ init_ref_VecDeque_k(k_tw, self_ref_tw);
                    //@ open_frac_borrow(k_tw, ref_initialized_(self_ref_tw), 1/2);
                    //@ open [?ftw]ref_initialized_::<VecDeque<T, A>>(self_ref_tw)();
                    let w = self.to_wrapped_index({
                        //@ open VecDeque_share_(k_tw, t, self, alloc_id, buf_ptr, cap, nh_val, len);
                        //@ open_frac_borrow(k_tw, VecDeque_frac_borrow_content(self, nh_val, len), 1/4);
                        //@ open [?fltw]VecDeque_frac_borrow_content::<T, A>(self, nh_val, len)();
                        let l_val = self.len;
                        //@ close [fltw]VecDeque_frac_borrow_content::<T, A>(self, nh_val, len)();
                        //@ close_frac_borrow(fltw, VecDeque_frac_borrow_content(self, nh_val, len));
                        l_val
                    });
                    //@ close [ftw]ref_initialized_::<VecDeque<T, A>>(self_ref_tw)();
                    //@ close_frac_borrow(ftw, ref_initialized_(self_ref_tw));
                    //@ end_lifetime(k_tw);
                    //@ end_share_VecDeque(self);
                    //@ VecDeque_raw_inv2();
                    w
                },
                {
                    //@ open_points_to(self);
                    let h = self.head;
                    //@ close_points_to(self);
                    h
                },
                k,
            );
        }
        //@ rotate_right_finish::<T>(std::mem::size_of::<T>() == 0, alloc_id.lft, t, buf_ptr, cap, head, nh_val, len, k, rr_vs);
    }

    /// Binary searches this `VecDeque` for a given element.
    /// If the `VecDeque` is not sorted, the returned result is unspecified and
    /// meaningless.
    ///
    /// If the value is found then [`Result::Ok`] is returned, containing the
    /// index of the matching element. If there are multiple matches, then any
    /// one of the matches could be returned. If the value is not found then
    /// [`Result::Err`] is returned, containing the index where a matching
    /// element could be inserted while maintaining sorted order.
    ///
    /// See also [`binary_search_by`], [`binary_search_by_key`], and [`partition_point`].
    ///
    /// [`binary_search_by`]: VecDeque::binary_search_by
    /// [`binary_search_by_key`]: VecDeque::binary_search_by_key
    /// [`partition_point`]: VecDeque::partition_point
    ///
    /// # Examples
    ///
    /// Looks up a series of four elements. The first is found, with a
    /// uniquely determined position; the second and third are not
    /// found; the fourth could match any position in `[1, 4]`.
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<_> = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55].into();
    ///
    /// assert_eq!(deque.binary_search(&13),  Ok(9));
    /// assert_eq!(deque.binary_search(&4),   Err(7));
    /// assert_eq!(deque.binary_search(&100), Err(13));
    /// let r = deque.binary_search(&1);
    /// assert!(matches!(r, Ok(1..=4)));
    /// ```
    ///
    /// If you want to insert an item to a sorted deque, while maintaining
    /// sort order, consider using [`partition_point`]:
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<_> = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55].into();
    /// let num = 42;
    /// let idx = deque.partition_point(|&x| x <= num);
    /// // If `num` is unique, `s.partition_point(|&x| x < num)` (with `<`) is equivalent to
    /// // `s.binary_search(&num).unwrap_or_else(|x| x)`, but using `<=` may allow `insert`
    /// // to shift less elements.
    /// deque.insert(idx, num);
    /// assert_eq!(deque, &[0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 42, 55]);
    /// ```
    #[stable(feature = "vecdeque_binary_search", since = "1.54.0")]
    #[inline]
    pub fn binary_search(&self, x: &T) -> Result<usize, usize>
    where
        T: Ord,
    {
        self.binary_search_by(|e| e.cmp(x))
    }

    /// Binary searches this `VecDeque` with a comparator function.
    ///
    /// The comparator function should return an order code that indicates
    /// whether its argument is `Less`, `Equal` or `Greater` the desired
    /// target.
    /// If the `VecDeque` is not sorted or if the comparator function does not
    /// implement an order consistent with the sort order of the underlying
    /// `VecDeque`, the returned result is unspecified and meaningless.
    ///
    /// If the value is found then [`Result::Ok`] is returned, containing the
    /// index of the matching element. If there are multiple matches, then any
    /// one of the matches could be returned. If the value is not found then
    /// [`Result::Err`] is returned, containing the index where a matching
    /// element could be inserted while maintaining sorted order.
    ///
    /// See also [`binary_search`], [`binary_search_by_key`], and [`partition_point`].
    ///
    /// [`binary_search`]: VecDeque::binary_search
    /// [`binary_search_by_key`]: VecDeque::binary_search_by_key
    /// [`partition_point`]: VecDeque::partition_point
    ///
    /// # Examples
    ///
    /// Looks up a series of four elements. The first is found, with a
    /// uniquely determined position; the second and third are not
    /// found; the fourth could match any position in `[1, 4]`.
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<_> = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55].into();
    ///
    /// assert_eq!(deque.binary_search_by(|x| x.cmp(&13)),  Ok(9));
    /// assert_eq!(deque.binary_search_by(|x| x.cmp(&4)),   Err(7));
    /// assert_eq!(deque.binary_search_by(|x| x.cmp(&100)), Err(13));
    /// let r = deque.binary_search_by(|x| x.cmp(&1));
    /// assert!(matches!(r, Ok(1..=4)));
    /// ```
    #[stable(feature = "vecdeque_binary_search", since = "1.54.0")]
    pub fn binary_search_by<'a, F>(&'a self, mut f: F) -> Result<usize, usize>
    where
        F: FnMut(&'a T) -> Ordering,
    {
        let (front, back) = self.as_slices();
        let cmp_back = back.first().map(&mut f);

        if let Some(Ordering::Equal) = cmp_back {
            Ok(front.len())
        } else if let Some(Ordering::Less) = cmp_back {
            back.binary_search_by(f).map(|idx| idx + front.len()).map_err(|idx| idx + front.len())
        } else {
            front.binary_search_by(f)
        }
    }

    /// Binary searches this `VecDeque` with a key extraction function.
    ///
    /// Assumes that the deque is sorted by the key, for instance with
    /// [`make_contiguous().sort_by_key()`] using the same key extraction function.
    /// If the deque is not sorted by the key, the returned result is
    /// unspecified and meaningless.
    ///
    /// If the value is found then [`Result::Ok`] is returned, containing the
    /// index of the matching element. If there are multiple matches, then any
    /// one of the matches could be returned. If the value is not found then
    /// [`Result::Err`] is returned, containing the index where a matching
    /// element could be inserted while maintaining sorted order.
    ///
    /// See also [`binary_search`], [`binary_search_by`], and [`partition_point`].
    ///
    /// [`make_contiguous().sort_by_key()`]: VecDeque::make_contiguous
    /// [`binary_search`]: VecDeque::binary_search
    /// [`binary_search_by`]: VecDeque::binary_search_by
    /// [`partition_point`]: VecDeque::partition_point
    ///
    /// # Examples
    ///
    /// Looks up a series of four elements in a slice of pairs sorted by
    /// their second elements. The first is found, with a uniquely
    /// determined position; the second and third are not found; the
    /// fourth could match any position in `[1, 4]`.
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<_> = [(0, 0), (2, 1), (4, 1), (5, 1),
    ///          (3, 1), (1, 2), (2, 3), (4, 5), (5, 8), (3, 13),
    ///          (1, 21), (2, 34), (4, 55)].into();
    ///
    /// assert_eq!(deque.binary_search_by_key(&13, |&(a, b)| b),  Ok(9));
    /// assert_eq!(deque.binary_search_by_key(&4, |&(a, b)| b),   Err(7));
    /// assert_eq!(deque.binary_search_by_key(&100, |&(a, b)| b), Err(13));
    /// let r = deque.binary_search_by_key(&1, |&(a, b)| b);
    /// assert!(matches!(r, Ok(1..=4)));
    /// ```
    #[stable(feature = "vecdeque_binary_search", since = "1.54.0")]
    #[inline]
    pub fn binary_search_by_key<'a, B, F>(&'a self, b: &B, mut f: F) -> Result<usize, usize>
    where
        F: FnMut(&'a T) -> B,
        B: Ord,
    {
        self.binary_search_by(|k| f(k).cmp(b))
    }

    /// Returns the index of the partition point according to the given predicate
    /// (the index of the first element of the second partition).
    ///
    /// The deque is assumed to be partitioned according to the given predicate.
    /// This means that all elements for which the predicate returns true are at the start of the deque
    /// and all elements for which the predicate returns false are at the end.
    /// For example, `[7, 15, 3, 5, 4, 12, 6]` is partitioned under the predicate `x % 2 != 0`
    /// (all odd numbers are at the start, all even at the end).
    ///
    /// If the deque is not partitioned, the returned result is unspecified and meaningless,
    /// as this method performs a kind of binary search.
    ///
    /// See also [`binary_search`], [`binary_search_by`], and [`binary_search_by_key`].
    ///
    /// [`binary_search`]: VecDeque::binary_search
    /// [`binary_search_by`]: VecDeque::binary_search_by
    /// [`binary_search_by_key`]: VecDeque::binary_search_by_key
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<_> = [1, 2, 3, 3, 5, 6, 7].into();
    /// let i = deque.partition_point(|&x| x < 5);
    ///
    /// assert_eq!(i, 4);
    /// assert!(deque.iter().take(i).all(|&x| x < 5));
    /// assert!(deque.iter().skip(i).all(|&x| !(x < 5)));
    /// ```
    ///
    /// If you want to insert an item to a sorted deque, while maintaining
    /// sort order:
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<_> = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55].into();
    /// let num = 42;
    /// let idx = deque.partition_point(|&x| x < num);
    /// deque.insert(idx, num);
    /// assert_eq!(deque, &[0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 42, 55]);
    /// ```
    #[stable(feature = "vecdeque_binary_search", since = "1.54.0")]
    pub fn partition_point<P>(&self, mut pred: P) -> usize
    where
        P: FnMut(&T) -> bool,
    {
        let (front, back) = self.as_slices();

        if let Some(true) = back.first().map(&mut pred) {
            back.partition_point(pred) + front.len()
        } else {
            front.partition_point(pred)
        }
    }
}

impl<T: Clone, A: Allocator> VecDeque<T, A> {
    /// Modifies the deque in-place so that `len()` is equal to new_len,
    /// either by removing excess elements from the back or by appending clones of `value`
    /// to the back.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(5);
    /// buf.push_back(10);
    /// buf.push_back(15);
    /// assert_eq!(buf, [5, 10, 15]);
    ///
    /// buf.resize(2, 0);
    /// assert_eq!(buf, [5, 10]);
    ///
    /// buf.resize(5, 20);
    /// assert_eq!(buf, [5, 10, 20, 20, 20]);
    /// ```
    #[stable(feature = "deque_extras", since = "1.16.0")]
    pub fn resize(&mut self, new_len: usize, value: T) {
        if new_len > self.len() {
            let extra = new_len - self.len();
            self.extend(repeat_n(value, extra))
        } else {
            self.truncate(new_len);
        }
    }

    /// Clones the elements at the range `src` and appends them to the end.
    ///
    /// # Panics
    ///
    /// Panics if the starting index is greater than the end index
    /// or if either index is greater than the length of the vector.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(deque_extend_front)]
    /// use std::collections::VecDeque;
    ///
    /// let mut characters = VecDeque::from(['a', 'b', 'c', 'd', 'e']);
    /// characters.extend_from_within(2..);
    /// assert_eq!(characters, ['a', 'b', 'c', 'd', 'e', 'c', 'd', 'e']);
    ///
    /// let mut numbers = VecDeque::from([0, 1, 2, 3, 4]);
    /// numbers.extend_from_within(..2);
    /// assert_eq!(numbers, [0, 1, 2, 3, 4, 0, 1]);
    ///
    /// let mut strings = VecDeque::from([String::from("hello"), String::from("world"), String::from("!")]);
    /// strings.extend_from_within(1..=2);
    /// assert_eq!(strings, ["hello", "world", "!", "world", "!"]);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "deque_extend_front", issue = "146975")]
    pub fn extend_from_within<R>(&mut self, src: R)
    where
        R: RangeBounds<usize>,
    {
        let range = slice::range(src, ..self.len());
        self.reserve(range.len());

        // SAFETY:
        // - `slice::range` guarantees that the given range is valid for indexing self
        // - at least `range.len()` additional space is available
        unsafe {
            self.spec_extend_from_within(range);
        }
    }

    /// Clones the elements at the range `src` and prepends them to the front.
    ///
    /// # Panics
    ///
    /// Panics if the starting index is greater than the end index
    /// or if either index is greater than the length of the vector.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(deque_extend_front)]
    /// use std::collections::VecDeque;
    ///
    /// let mut characters = VecDeque::from(['a', 'b', 'c', 'd', 'e']);
    /// characters.prepend_from_within(2..);
    /// assert_eq!(characters, ['c', 'd', 'e', 'a', 'b', 'c', 'd', 'e']);
    ///
    /// let mut numbers = VecDeque::from([0, 1, 2, 3, 4]);
    /// numbers.prepend_from_within(..2);
    /// assert_eq!(numbers, [0, 1, 0, 1, 2, 3, 4]);
    ///
    /// let mut strings = VecDeque::from([String::from("hello"), String::from("world"), String::from("!")]);
    /// strings.prepend_from_within(1..=2);
    /// assert_eq!(strings, ["world", "!", "hello", "world", "!"]);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "deque_extend_front", issue = "146975")]
    pub fn prepend_from_within<R>(&mut self, src: R)
    where
        R: RangeBounds<usize>,
    {
        let range = slice::range(src, ..self.len());
        self.reserve(range.len());

        // SAFETY:
        // - `slice::range` guarantees that the given range is valid for indexing self
        // - at least `range.len()` additional space is available
        unsafe {
            self.spec_prepend_from_within(range);
        }
    }
}

/// Associated functions have the following preconditions:
///
/// - `src` needs to be a valid range: `src.start <= src.end <= self.len()`.
/// - The buffer must have enough spare capacity: `self.capacity() - self.len() >= src.len()`.
#[cfg(not(no_global_oom_handling))]
trait SpecExtendFromWithin {
    unsafe fn spec_extend_from_within(&mut self, src: Range<usize>);

    unsafe fn spec_prepend_from_within(&mut self, src: Range<usize>);
}

#[cfg(not(no_global_oom_handling))]
impl<T: Clone, A: Allocator> SpecExtendFromWithin for VecDeque<T, A> {
    default unsafe fn spec_extend_from_within(&mut self, src: Range<usize>) {
        let dst = self.len();
        let count = src.end - src.start;
        let src = src.start;

        // SAFETY:
        // - Ranges do not overlap: src entirely spans initialized values, dst entirely spans uninitialized values.
        // - Ranges are in bounds: guaranteed by the caller.
        let ranges = unsafe { self.nonoverlapping_ranges(src, dst, count, self.head) };

        // `len` is updated after every clone to prevent leaking and
        // leave the deque in the right state when a clone implementation panics

        for (src, dst, count) in ranges {
            for offset in 0..count {
                // SAFETY: The allocations of `dst` and `src` go up to `count` elems,
                // and `nonoverlapping_ranges` ensures `dst` and `src` are valid
                // for writes and reads respectively.
                unsafe { dst.add(offset).write((*src.add(offset)).clone()) };
                self.len += 1;
            }
        }
    }

    default unsafe fn spec_prepend_from_within(&mut self, src: Range<usize>) {
        let dst = 0;
        let count = src.end - src.start;
        let src = src.start + count;

        let new_head = self.wrap_sub(self.head, count);
        let cap = self.capacity();

        // SAFETY:
        // - Ranges do not overlap: src entirely spans initialized values, dst entirely spans uninitialized values.
        // - Ranges are in bounds: guaranteed by the caller.
        let ranges = unsafe { self.nonoverlapping_ranges(src, dst, count, new_head) };

        // Cloning is done in reverse because we prepend to the front of the deque,
        // we can't get holes in the *logical* buffer.
        // `head` and `len` are updated after every clone to prevent leaking and
        // leave the deque in the right state when a clone implementation panics

        // Clone the first range
        let (src, dst, count) = ranges[1];
        for offset in (0..count).rev() {
            // ignore-tidy-undocumented-unsafe
            unsafe { dst.add(offset).write((*src.add(offset)).clone()) };
            // ignore-tidy-undocumented-unsafe
            self.head = unsafe { self.head.sub(1) };
            self.len += 1;
        }

        // Clone the second range
        let (src, dst, count) = ranges[0];
        let mut iter = (0..count).rev();
        if let Some(offset) = iter.next() {
            // ignore-tidy-undocumented-unsafe
            unsafe { dst.add(offset).write((*src.add(offset)).clone()) };
            // After the first clone of the second range, wrap `head` around
            if self.head.is_zero() {
                // SAFETY: the wrapped index may be temporarily equal to the capacity even if it
                // is not zero, because we subtract it one line below.
                // FIXME: should `from_arbitrary_number` be unsafe? its docs imply so...
                self.head = WrappedIndex::from_arbitrary_number(cap);
            }
            // ignore-tidy-undocumented-unsafe
            self.head = unsafe { self.head.sub(1) };
            self.len += 1;

            // Continue like normal
            for offset in iter {
                // ignore-tidy-undocumented-unsafe
                unsafe { dst.add(offset).write((*src.add(offset)).clone()) };
                // ignore-tidy-undocumented-unsafe
                self.head = unsafe { self.head.sub(1) };
                self.len += 1;
            }
        }
    }
}

#[cfg(not(no_global_oom_handling))]
impl<T: TrivialClone, A: Allocator> SpecExtendFromWithin for VecDeque<T, A> {
    unsafe fn spec_extend_from_within(&mut self, src: Range<usize>) {
        let dst = self.len();
        let count = src.end - src.start;
        let src = src.start;

        // SAFETY:
        // - Ranges do not overlap: src entirely spans initialized values, dst entirely spans uninitialized values.
        // - Ranges are in bounds: guaranteed by the caller.
        let ranges = unsafe { self.nonoverlapping_ranges(src, dst, count, self.head) };
        for (src, dst, count) in ranges {
            // SAFETY: Ditto.
            unsafe { ptr::copy_nonoverlapping(src, dst, count) };
        }

        // SAFETY:
        // - The elements were just initialized by `copy_nonoverlapping`
        self.len += count;
    }

    unsafe fn spec_prepend_from_within(&mut self, src: Range<usize>) {
        let dst = 0;
        let count = src.end - src.start;
        let src = src.start + count;

        let new_head = self.wrap_sub(self.head, count);

        // SAFETY:
        // - Ranges do not overlap: src entirely spans initialized values, dst entirely spans uninitialized values.
        // - Ranges are in bounds: guaranteed by the caller.
        let ranges = unsafe { self.nonoverlapping_ranges(src, dst, count, new_head) };
        for (src, dst, count) in ranges {
            // SAFETY: Ditto.
            unsafe { ptr::copy_nonoverlapping(src, dst, count) };
        }

        // SAFETY:
        // - The elements were just initialized by `copy_nonoverlapping`
        self.head = new_head;
        self.len += count;
    }
}

use index::{WrappedIndex, wrap_index};

// The code is separated into a module to make it harder to construct a BufferIndex without
// going through wrapping.
mod index {
    use core::cmp::Ordering;

    /// Returns the index in the underlying buffer for a given logical element index.
    #[inline]
    pub(super) fn wrap_index(logical_index: usize, capacity: usize) -> WrappedIndex
    //@ req true;
    //@ ens result.0 == (if logical_index >= capacity { logical_index - capacity } else { logical_index });
    /*@
    safety_proof {
        let r = call();
        close <WrappedIndex>.own(_t, r);
    }
    @*/
    {
        if cfg!(debug_assertions) { //~allow_dead_code
            assert!(
                (logical_index == 0 && capacity == 0)
                    || logical_index < capacity
                    || (logical_index - capacity) < capacity
            );
        }
        if logical_index >= capacity {
            WrappedIndex(logical_index - capacity)
        } else {
            WrappedIndex(logical_index)
        }
    }

    /// Represents an index that can be safely used to index the VecDeque buffer.
    /// It exists as a separate type to avoid passing logical (unwrapped) indices to various
    /// VecDeque functions by accident.
    ///
    /// The invariant of this index is that it is always < VecDeque capacity, unless the VecDeque
    /// is empty (in that case the index can be 0 when the capacity is 0).
    #[derive(Copy, Clone, Debug, PartialOrd, Ord, PartialEq, Eq)]
    #[repr(transparent)]
    pub(super) struct WrappedIndex(usize);

    /*@
    pred <WrappedIndex>.own(t, v) = 0 <= v.0 &*& v.0 <= usize::MAX;

    lem WrappedIndex_send(t1: thread_id_t)
        req WrappedIndex_own(?t0, ?v);
        ens WrappedIndex_own(t1, v);
    {
        open WrappedIndex_own(t0, v);
        close WrappedIndex_own(t1, v);
    }

    lem open_WrappedIndex_own(t: thread_id_t, v: WrappedIndex)
        req <WrappedIndex>.own(t, v);
        ens 0 <= v.0 &*& v.0 <= usize::MAX;
    {
        open <WrappedIndex>.own(t, v);
    }

    lem close_WrappedIndex_own(t: thread_id_t, v: WrappedIndex)
        req 0 <= v.0 &*& v.0 <= usize::MAX;
        ens <WrappedIndex>.own(t, v);
    {
        close <WrappedIndex>.own(t, v);
    }
    @*/

    impl WrappedIndex {
        /// The newly constructed index has to be in-bounds for the VecDeque
        /// that uses the index.
        #[inline(always)]
        pub(super) fn from_arbitrary_number(index: usize) -> Self
        //@ req true;
        //@ ens result.0 == index;
        /*@
        safety_proof {
            let r = call();
            close <WrappedIndex>.own(_t, r);
        }
        @*/
        {
            Self(index)
        }

        /// Safety invariant: the newly constructed index must still be in-bounds for the VecDeque
        #[inline(always)]
        pub(super) unsafe fn add(self, offset: usize) -> Self
        //@ req 0 <= self.0 &*& self.0 + offset <= usize::MAX;
        //@ ens result.0 == self.0 + offset;
        {
            Self(self.0 + offset)
        }

        /// Safety invariant: the newly constructed index must still be in-bounds for the VecDeque
        #[inline(always)]
        pub(super) unsafe fn sub(self, offset: usize) -> Self
        //@ req 0 <= self.0 &*& self.0 >= offset &*& self.0 <= usize::MAX;
        //@ ens result.0 == self.0 - offset;
        {
            if cfg!(debug_assertions) { //~allow_dead_code
                if !(self.0 >= offset) { //~allow_dead_code
                    core::panicking::panic("assertion failed: self.0 >= offset"); //~allow_dead_code
                }
            }
            Self(self.0 - offset)
        }

        #[inline(always)]
        pub(super) const fn zero() -> Self
        //@ req true;
        //@ ens result.0 == 0;
        /*@
        safety_proof {
            let r = call();
            close <WrappedIndex>.own(_t, r);
        }
        @*/
        {
            Self(0)
        }

        #[inline(always)]
        pub(super) fn abs_diff(self, other: Self) -> usize
        //@ req 0 <= self.0 &*& self.0 <= usize::MAX &*& 0 <= other.0 &*& other.0 <= usize::MAX;
        //@ ens result == (if self.0 >= other.0 { self.0 - other.0 } else { other.0 - self.0 });
        /*@
        safety_proof {
            open <WrappedIndex>.own(_t, self);
            open <WrappedIndex>.own(_t, other);
            call();
        }
        @*/
        {
            super::usize_abs_diff__VeriFast_wrapper(self.0, other.0)
        }

        #[inline(always)]
        pub(super) fn as_index(self) -> usize
        //@ req 0 <= self.0 &*& self.0 <= usize::MAX;
        //@ ens result == self.0;
        /*@
        safety_proof {
            open <WrappedIndex>.own(_t, self);
            call();
        }
        @*/
        {
            self.0
        }

        #[inline(always)]
        pub(super) fn is_zero(self) -> bool
        //@ req 0 <= self.0 &*& self.0 <= usize::MAX;
        //@ ens result == (self.0 == 0);
        /*@
        safety_proof {
            open <WrappedIndex>.own(_t, self);
            call();
        }
        @*/
        {
            self.0 == 0
        }

        pub(super) unsafe fn le_usize__VeriFast_wrapper(&self, rhs: usize) -> bool
        //@ req [?f](*self |-> ?v);
        //@ ens [f](*self |-> v) &*& result == (v.0 <= rhs);
        //@ on_unwind_ens false;
        //@ assume_correct
        {
            core::cmp::PartialOrd::le(self, &rhs)
        }

        pub(super) unsafe fn lt_usize__VeriFast_wrapper(&self, rhs: usize) -> bool
        //@ req [?f](*self |-> ?v);
        //@ ens [f](*self |-> v) &*& result == (v.0 < rhs);
        //@ on_unwind_ens false;
        //@ assume_correct
        {
            core::cmp::PartialOrd::lt(self, &rhs)
        }

        pub(super) unsafe fn eq_wrapped_ptr__VeriFast_wrapper(&self, rhs: *const WrappedIndex) -> bool
        //@ req [?f1](*self).0 |-> ?v1 &*& [?f2](*rhs).0 |-> ?v2;
        //@ ens [f1](*self).0 |-> v1 &*& [f2](*rhs).0 |-> v2 &*& result == (v1 == v2);
        //@ on_unwind_ens false;
        //@ assume_correct
        {
            unsafe { core::cmp::PartialEq::eq(self, &*rhs) }
        }

        pub(super) unsafe fn lt_usize_ptr__VeriFast_wrapper(&self, rhs: *const usize) -> bool
        //@ req [?f1](*self |-> ?v1) &*& [?f2](*rhs |-> ?v2);
        //@ ens [f1](*self |-> v1) &*& [f2](*rhs |-> v2) &*& result == (v1.0 < v2);
        //@ on_unwind_ens false;
        //@ assume_correct
        {
            unsafe { core::cmp::PartialOrd::lt(self, &*rhs) }
        }
    }

    impl core::ops::Add<usize> for WrappedIndex {
        // The output might not be wrapped anymore
        type Output = usize;

        #[inline(always)]
        fn add(self, rhs: usize) -> Self::Output {
            self.0 + rhs
        }
    }

    impl core::fmt::Display for WrappedIndex {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            self.0.fmt(f)
        }
    }

    impl core::cmp::PartialEq<usize> for WrappedIndex {
        #[inline(always)]
        fn eq(&self, other: &usize) -> bool {
            self.0.eq(other)
        }
    }

    impl core::cmp::PartialOrd<usize> for WrappedIndex {
        #[inline(always)]
        fn partial_cmp(&self, other: &usize) -> Option<Ordering> {
            self.0.partial_cmp(other)
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: PartialEq, A: Allocator> PartialEq for VecDeque<T, A> {
    fn eq(&self, other: &Self) -> bool {
        if self.len != other.len() {
            return false;
        }
        let (sa, sb) = self.as_slices();
        let (oa, ob) = other.as_slices();
        if sa.len() == oa.len() {
            sa == oa && sb == ob
        } else if sa.len() < oa.len() {
            // Always divisible in three sections, for example:
            // self:  [a b c|d e f]
            // other: [0 1 2 3|4 5]
            // front = 3, mid = 1,
            // [a b c] == [0 1 2] && [d] == [3] && [e f] == [4 5]
            let front = sa.len();
            let mid = oa.len() - front;

            let (oa_front, oa_mid) = oa.split_at(front);
            let (sb_mid, sb_back) = sb.split_at(mid);
            debug_assert_eq!(sa.len(), oa_front.len());
            debug_assert_eq!(sb_mid.len(), oa_mid.len());
            debug_assert_eq!(sb_back.len(), ob.len());
            sa == oa_front && sb_mid == oa_mid && sb_back == ob
        } else {
            let front = oa.len();
            let mid = sa.len() - front;

            let (sa_front, sa_mid) = sa.split_at(front);
            let (ob_mid, ob_back) = ob.split_at(mid);
            debug_assert_eq!(sa_front.len(), oa.len());
            debug_assert_eq!(sa_mid.len(), ob_mid.len());
            debug_assert_eq!(sb.len(), ob_back.len());
            sa_front == oa && sa_mid == ob_mid && sb == ob_back
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Eq, A: Allocator> Eq for VecDeque<T, A> {}

__impl_slice_eq1! { [] VecDeque<T, A>, Vec<U, A>, }
__impl_slice_eq1! { [] VecDeque<T, A>, &[U], }
__impl_slice_eq1! { [] VecDeque<T, A>, &mut [U], }
__impl_slice_eq1! { [const N: usize] VecDeque<T, A>, [U; N], }
__impl_slice_eq1! { [const N: usize] VecDeque<T, A>, &[U; N], }
__impl_slice_eq1! { [const N: usize] VecDeque<T, A>, &mut [U; N], }

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: PartialOrd, A: Allocator> PartialOrd for VecDeque<T, A> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        self.iter().partial_cmp(other.iter())
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Ord, A: Allocator> Ord for VecDeque<T, A> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.iter().cmp(other.iter())
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Hash, A: Allocator> Hash for VecDeque<T, A> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_length_prefix(self.len);
        // It's not possible to use Hash::hash_slice on slices
        // returned by as_slices method as their length can vary
        // in otherwise identical deques.
        //
        // Hasher only guarantees equivalence for the exact same
        // set of calls to its methods.
        self.iter().for_each(|elem| elem.hash(state));
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> Index<usize> for VecDeque<T, A> {
    type Output = T;

    #[inline]
    fn index(&self, index: usize) -> &T {
        self.get(index).expect("out of bounds access")
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> IndexMut<usize> for VecDeque<T, A> {
    #[inline]
    fn index_mut(&mut self, index: usize) -> &mut T {
        self.get_mut(index).expect("out of bounds access")
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> FromIterator<T> for VecDeque<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> VecDeque<T> {
        SpecFromIter::spec_from_iter(iter.into_iter())
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> IntoIterator for VecDeque<T, A> {
    type Item = T;
    type IntoIter = IntoIter<T, A>;

    /// Consumes the deque into a front-to-back iterator yielding elements by
    /// value.
    fn into_iter(self) -> IntoIter<T, A> {
        IntoIter::new(self)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, A: Allocator> IntoIterator for &'a VecDeque<T, A> {
    type Item = &'a T;
    type IntoIter = Iter<'a, T>;

    fn into_iter(self) -> Iter<'a, T> {
        self.iter()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, A: Allocator> IntoIterator for &'a mut VecDeque<T, A> {
    type Item = &'a mut T;
    type IntoIter = IterMut<'a, T>;

    fn into_iter(self) -> IterMut<'a, T> {
        self.iter_mut()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> Extend<T> for VecDeque<T, A> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        <Self as SpecExtend<T, I::IntoIter>>::spec_extend(self, iter.into_iter());
    }

    #[inline]
    fn extend_one(&mut self, elem: T) {
        self.push_back(elem);
    }

    #[inline]
    fn extend_reserve(&mut self, additional: usize) {
        self.reserve(additional);
    }

    #[inline]
    unsafe fn extend_one_unchecked(&mut self, item: T) {
        // SAFETY: Our preconditions ensure the space has been reserved, and `extend_reserve` is implemented correctly.
        unsafe {
            self.push_unchecked(item);
        }
    }
}

#[stable(feature = "extend_ref", since = "1.2.0")]
impl<'a, T: 'a + Copy, A: Allocator> Extend<&'a T> for VecDeque<T, A> {
    fn extend<I: IntoIterator<Item = &'a T>>(&mut self, iter: I) {
        self.spec_extend(iter.into_iter());
    }

    #[inline]
    fn extend_one(&mut self, &elem: &'a T) {
        self.push_back(elem);
    }

    #[inline]
    fn extend_reserve(&mut self, additional: usize) {
        self.reserve(additional);
    }

    #[inline]
    unsafe fn extend_one_unchecked(&mut self, &item: &'a T) {
        // SAFETY: Our preconditions ensure the space has been reserved, and `extend_reserve` is implemented correctly.
        unsafe {
            self.push_unchecked(item);
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: fmt::Debug, A: Allocator> fmt::Debug for VecDeque<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

#[stable(feature = "vecdeque_vec_conversions", since = "1.10.0")]
impl<T, A: AllocatorNightly> From<Vec<T, A>> for VecDeque<T, A> {
    /// Turn a [`Vec<T>`] into a [`VecDeque<T>`].
    ///
    /// [`Vec<T>`]: crate::vec::Vec
    /// [`VecDeque<T>`]: crate::collections::VecDeque
    ///
    /// This conversion is guaranteed to run in *O*(1) time
    /// and to not re-allocate the `Vec`'s buffer or allocate
    /// any additional memory.
    #[inline]
    fn from(other: Vec<T, A>) -> Self {
        let (ptr, len, cap, alloc) = other.into_raw_parts_with_allocator();
        Self {
            head: WrappedIndex::zero(),
            len,
            // ignore-tidy-undocumented-unsafe
            buf: unsafe { RawVec::from_raw_parts_in(ptr, cap, alloc) },
        }
    }
}

#[stable(feature = "vecdeque_vec_conversions", since = "1.10.0")]
impl<T, A: Allocator> From<VecDeque<T, A>> for Vec<T, A> {
    /// Turn a [`VecDeque<T>`] into a [`Vec<T>`].
    ///
    /// [`Vec<T>`]: crate::vec::Vec
    /// [`VecDeque<T>`]: crate::collections::VecDeque
    ///
    /// This never needs to re-allocate, but does need to do *O*(*n*) data movement if
    /// the circular buffer doesn't happen to be at the beginning of the allocation.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// // This one is *O*(1).
    /// let deque: VecDeque<_> = (1..5).collect();
    /// let ptr = deque.as_slices().0.as_ptr();
    /// let vec = Vec::from(deque);
    /// assert_eq!(vec, [1, 2, 3, 4]);
    /// assert_eq!(vec.as_ptr(), ptr);
    ///
    /// // This one needs data rearranging.
    /// let mut deque: VecDeque<_> = (1..5).collect();
    /// deque.push_front(9);
    /// deque.push_front(8);
    /// let ptr = deque.as_slices().1.as_ptr();
    /// let vec = Vec::from(deque);
    /// assert_eq!(vec, [8, 9, 1, 2, 3, 4]);
    /// assert_eq!(vec.as_ptr(), ptr);
    /// ```
    fn from(mut other: VecDeque<T, A>) -> Self {
        other.make_contiguous();

        // ignore-tidy-undocumented-unsafe
        unsafe {
            let other = ManuallyDrop::new(other);
            let buf = other.buf.ptr();
            let len = other.len();
            let cap = other.capacity();
            let alloc = ptr::read(other.allocator());

            if !other.head.is_zero() {
                ptr::copy(buf.add(other.head.as_index()), buf, len);
            }
            Vec::from_raw_parts_in(buf, len, cap, alloc)
        }
    }
}

#[stable(feature = "std_collections_from_array", since = "1.56.0")]
impl<T, const N: usize> From<[T; N]> for VecDeque<T> {
    /// Converts a `[T; N]` into a `VecDeque<T>`.
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deq1 = VecDeque::from([1, 2, 3, 4]);
    /// let deq2: VecDeque<_> = [1, 2, 3, 4].into();
    /// assert_eq!(deq1, deq2);
    /// ```
    fn from(arr: [T; N]) -> Self {
        let mut deq = VecDeque::with_capacity(N);
        let arr = ManuallyDrop::new(arr);
        if !<T>::IS_ZST {
            // SAFETY: VecDeque::with_capacity ensures that there is enough capacity.
            unsafe {
                ptr::copy_nonoverlapping(arr.as_ptr(), deq.ptr(), N);
            }
        }
        deq.head = WrappedIndex::zero();
        deq.len = N;
        deq
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use core::kani;

    use crate::collections::VecDeque;

    #[kani::proof]
    fn check_vecdeque_swap() {
        // The array's length is set to an arbitrary value, which defines its size.
        // In this case, implementing a dynamic array is not possible using any_array
        // The more elements in the array the longer the veification time.
        const ARRAY_LEN: usize = 40;
        let mut arr: [u32; ARRAY_LEN] = kani::Arbitrary::any_array();
        let mut deque: VecDeque<u32> = VecDeque::from(arr);
        let len = deque.len();

        // Generate valid indices within bounds
        let i = kani::any_where(|&x: &usize| x < len);
        let j = kani::any_where(|&x: &usize| x < len);

        // Capture the elements at i and j before the swap
        let elem_i_before = deque[i];
        let elem_j_before = deque[j];

        // Perform the swap
        deque.swap(i, j);

        // Postcondition: Verify elements have swapped places
        assert_eq!(deque[i], elem_j_before);
        assert_eq!(deque[j], elem_i_before);

        // Ensure other elements remain unchanged
        let k = kani::any_where(|&x: &usize| x < len);
        if k != i && k != j {
            assert!(deque[k] == arr[k]);
        }
    }
}


unsafe fn usize_unchecked_sub__VeriFast_wrapper(a: usize, b: usize) -> usize
//@ req b <= a;
//@ ens result == a - b;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { a.unchecked_sub(b) }
}

fn usize_abs_diff__VeriFast_wrapper(a: usize, b: usize) -> usize
//@ req true;
//@ ens result == (if a >= b { a - b } else { b - a });
//@ on_unwind_ens false;
//@ assume_correct
{
    a.abs_diff(b)
}

fn usize_wrapping_add__VeriFast_wrapper(a: usize, b: usize) -> usize
//@ req true;
//@ ens result == wrapping_add_usize(a, b);
//@ on_unwind_ens false;
//@ assume_correct
{
    a.wrapping_add(b)
}

fn usize_min__VeriFast_wrapper(a: usize, b: usize) -> usize
//@ req true;
//@ ens result == (if a <= b { a } else { b });
//@ on_unwind_ens false;
//@ assume_correct
{
    cmp::min(a, b)
}

unsafe fn wrapped_index_add_usize__VeriFast_wrapper(a: WrappedIndex, b: usize) -> usize
//@ req 0 <= a.0 &*& a.0 + b <= usize::MAX;
//@ ens result == a.0 + b;
//@ on_unwind_ens false;
//@ assume_correct
{
    a + b
}

fn slice_as_ptr__VeriFast_wrapper<T>(s: &[T]) -> *const T
//@ req true;
//@ ens result == s as *T;
//@ on_unwind_ens false;
//@ assume_correct
{
    s.as_ptr()
}

unsafe fn slice_split_at__VeriFast_wrapper<'a, T>(s: &'a [T], mid: usize) -> (&'a [T], &'a [T])
//@ req 0 <= mid &*& mid <= s.len();
//@ ens result.0 as *T == s as *T &*& result.0.len() == mid &*& result.1 as *T == (s as *T) + mid &*& result.1.len() == s.len() - mid;
//@ on_unwind_ens false;
//@ assume_correct
{
    s.split_at(mid)
}

unsafe fn write_iter_step__VeriFast_wrapper<T, A: Allocator>(
    deque: &mut VecDeque<T, A>,
    dst: WrappedIndex,
    i: usize,
    element: T,
    written: &mut usize,
)
/*@
req thread_token(?t) &*&
    *deque |-> ?d0 &*& VecDeque_raw(t, d0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len0) &*&
    *written |-> ?w0 &*& w0 + 1 <= usize::MAX &*&
    0 <= dst.0 &*& 0 <= i &*& dst.0 + i < cap &*&
    points_to_at_lft_::<T>(alloc_id.lft, buf_ptr + (dst.0 + i), _);
@*/
/*@
ens thread_token(t) &*&
    *deque |-> ?d1 &*& VecDeque_raw(t, d1, alloc_id, buf_ptr, cap, head, len0) &*&
    *written |-> w0 + 1 &*&
    points_to_at_lft::<T>(alloc_id.lft, buf_ptr + (dst.0 + i), element);
@*/
{
    //@ VecDeque_raw_inv2();
    unsafe {
        deque.buffer_write(dst.add(i), element);
        *written += 1;
    }
}

unsafe fn write_iter_call__VeriFast_wrapper<T, A: Allocator, I: Iterator<Item = T>>(
    deque: &mut VecDeque<T, A>,
    dst: WrappedIndex,
    iter: I,
    written: &mut usize,
)
/*@
req thread_token(?t) &*&
    *deque |-> ?d0 &*& VecDeque_raw(t, d0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len0) &*&
    *written |-> ?w0 &*&
    IterBound(t, iter, ?max_len) &*&
    0 <= dst.0 &*& dst.0 + max_len <= cap &*&
    w0 + max_len <= usize::MAX &*&
    array_at_lft_::<T>(alloc_id.lft, buf_ptr + dst.0, max_len, _);
@*/
/*@
ens thread_token(t) &*&
    *deque |-> ?d1 &*& VecDeque_raw(t, d1, alloc_id, buf_ptr, cap, head, len0) &*&
    IterExhausted(t, ?k) &*&
    *written |-> w0 + k &*&
    0 <= k &*& k <= max_len &*&
    array_at_lft::<T>(alloc_id.lft, buf_ptr + dst.0, k, ?elems) &*&
    foreach(elems, own::<T>(t)) &*&
    array_at_lft_::<T>(alloc_id.lft, buf_ptr + dst.0 + k, max_len - k, _);
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { deque.write_iter(dst, iter, written) };
}

unsafe fn by_ref_take__VeriFast_wrapper<'a, I: Iterator>(
    iter: &'a mut I,
    n: usize,
) -> core::iter::Take<ByRefSized<'a, I>>
/*@
req thread_token(?t) &*& *iter |-> ?it0 &*& IterBound(t, it0, ?max_len) &*&
    0 <= n &*& n <= max_len;
@*/
/*@
ens thread_token(t) &*&
    *iter |-> ?it1 &*&
    IterBound(t, result, n) &*&
    IterBoundRem(t, it1, max_len, n);
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    ByRefSized(iter).take(n)
}

unsafe fn iter_unlock__VeriFast_wrapper<I: Iterator>(iter: I) -> I
/*@
req thread_token(?t) &*&
    IterBoundRem(t, iter, ?max_len, ?n) &*&
    IterExhausted(t, ?k1) &*&
    0 <= k1 &*& k1 <= n &*& n <= max_len;
@*/
/*@
ens thread_token(t) &*&
    result == iter &*&
    IterBound(t, result, if k1 == n { max_len - n } else { 0 });
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    iter
}

unsafe fn iter_next_bound__VeriFast_wrapper<T, I: Iterator<Item = T>>(
    iter: &mut I,
) -> Option<T>
/*@
req thread_token(?t) &*& *iter |-> ?it0 &*& IterBound(t, it0, ?max_len);
@*/
/*@
ens thread_token(t) &*& *iter |-> ?it1 &*&
    match result {
        Option::Some(v) => 1 <= max_len &*& <T>.own(t, v) &*& IterBound(t, it1, max_len - 1),
        Option::None => <I>.own(t, it1)
    };
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    iter.next()
}

unsafe fn write_iter_step_idx__VeriFast_wrapper<T, A: Allocator>(
    deque: &mut VecDeque<T, A>,
    dst_idx: usize,
    i: usize,
    element: T,
    written: &mut usize,
)
/*@
req thread_token(?t) &*&
    *deque |-> ?d0 &*& VecDeque_raw(t, d0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len0) &*&
    *written |-> ?w0 &*& w0 + 1 <= usize::MAX &*&
    0 <= dst_idx &*& 0 <= i &*& dst_idx + i < cap &*&
    points_to_at_lft_::<T>(alloc_id.lft, buf_ptr + (dst_idx + i), _);
@*/
/*@
ens thread_token(t) &*&
    *deque |-> ?d1 &*& VecDeque_raw(t, d1, alloc_id, buf_ptr, cap, head, len0) &*&
    *written |-> w0 + 1 &*&
    points_to_at_lft::<T>(alloc_id.lft, buf_ptr + (dst_idx + i), element);
@*/
{
    unsafe {
        write_iter_step__VeriFast_wrapper(
            deque,
            WrappedIndex::from_arbitrary_number(dst_idx),
            i,
            element,
            written,
        );
    }
}

unsafe fn write_iter_loop__VeriFast_wrapper<T, A: Allocator, I: Iterator<Item = T>>(
    deque: &mut VecDeque<T, A>,
    dst: WrappedIndex,
    mut iter: I,
    written: &mut usize,
)
/*@
req thread_token(?t) &*&
    *deque |-> ?d0 &*& VecDeque_raw(t, d0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len0) &*&
    *written |-> ?w0 &*&
    IterBound(t, iter, ?max_len) &*&
    0 <= dst.0 &*& dst.0 + max_len <= cap &*&
    w0 + max_len <= usize::MAX &*&
    array_at_lft_::<T>(alloc_id.lft, buf_ptr + dst.0, max_len, _);
@*/
/*@
ens thread_token(t) &*&
    *deque |-> ?d1 &*& VecDeque_raw(t, d1, alloc_id, buf_ptr, cap, head, len0) &*&
    IterExhausted(t, ?k) &*&
    *written |-> w0 + k &*&
    0 <= k &*& k <= max_len &*&
    array_at_lft::<T>(alloc_id.lft, buf_ptr + dst.0, k, ?elems) &*&
    foreach(elems, own::<T>(t)) &*&
    array_at_lft_::<T>(alloc_id.lft, buf_ptr + dst.0 + k, max_len - k, _);
@*/
{
    //@ VecDeque_raw_inv2();
    //@ array_at_lft__inv::<T>();
    let dst_idx = dst.as_index();
    let mut i: usize = 0;
    //@ ptr_add_assoc::<T>(buf_ptr, dst.0, 0);
    //@ close array_at_lft::<T>(alloc_id.lft, buf_ptr + dst.0, 0, []);
    //@ close foreach::<T>([], own::<T>(t));
    loop {
        /*@
        inv thread_token(t) &*&
            0 <= i &*& i <= max_len &*&
            *deque |-> ?d_cur &*& VecDeque_raw(t, d_cur, alloc_id, buf_ptr, cap, head, len0) &*&
            *written |-> w0 + i &*&
            iter |-> ?it_cur &*& IterBound(t, it_cur, max_len - i) &*&
            array_at_lft::<T>(alloc_id.lft, buf_ptr + dst.0, i, ?es_cur) &*&
            foreach(es_cur, own::<T>(t)) &*&
            array_at_lft_::<T>(alloc_id.lft, buf_ptr + dst.0 + i, max_len - i, _);
        @*/
        if let Some(element) = unsafe { iter_next_bound__VeriFast_wrapper(&mut iter) } {
            //@ open array_at_lft_::<T>(alloc_id.lft, buf_ptr + dst.0 + i, max_len - i, _);
            //@ ptr_add_assoc::<T>(buf_ptr, dst.0, i);
            unsafe {
                write_iter_step_idx__VeriFast_wrapper(deque, dst_idx, i, element, written);
            }
            //@ array_at_lft_snoc::<T>(alloc_id.lft, buf_ptr + dst.0, i);
            //@ close own::<T>(t)(element);
            //@ close foreach::<T>([], own::<T>(t));
            //@ close foreach::<T>([element], own::<T>(t));
            //@ foreach_append(es_cur, [element]);
            //@ ptr_add_assoc::<T>(buf_ptr + dst.0, i, 1);
            i += 1;
        } else {
            //@ close IterExhausted(t, i);
            break;
        }
    }
}

unsafe fn prep_write_iter_guard_drop__VeriFast_wrapper<T, A: Allocator, G>()
/*@
req exists::<pair<thread_id_t, pair<*VecDeque<T, A>, usize>>>(?args) &*&
    exists::<G>(?g_val) &*&
    *fst(snd(args)) |-> ?d0 &*&
    VecDeque_raw(fst(args), d0, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len0) &*&
    len0 + snd(snd(args)) <= cap;
@*/
/*@
ens <G>.own(fst(args), g_val) &*&
    WriteIterGuardDropToken::<T, A>(fst(args), fst(snd(args)), alloc_id, buf_ptr, cap, head, len0, snd(snd(args)));
@*/
//@ on_unwind_ens false;
//@ assume_correct
{}

unsafe fn finish_write_iter_guard_drop__VeriFast_wrapper<T, A: Allocator>()
/*@
req exists::<pair<thread_id_t, *VecDeque<T, A>>>(?args) &*&
    WriteIterGuardDropToken::<T, A>(fst(args), snd(args), ?alloc_id, ?buf_ptr, ?cap, ?head, ?len0, ?written);
@*/
/*@
ens *snd(args) |-> ?d1 &*&
    VecDeque_raw(fst(args), d1, alloc_id, buf_ptr, cap, head, len0 + written);
@*/
//@ on_unwind_ens false;
//@ assume_correct
{}
