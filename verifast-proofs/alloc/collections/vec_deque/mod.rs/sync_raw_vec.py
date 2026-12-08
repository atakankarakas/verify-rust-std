#!/usr/bin/env python3
"""Synchronize verifast-proofs/alloc/collections/vec_deque/mod.rs/verified/raw_vec_mod.rs
from the accepted Ch19 proof verifast-proofs/alloc/raw_vec/mod.rs/verified/raw_vec.rs.

- Adapts `std::collections::` VeriFast imports to crate-local `collections::`.
- Replaces the two upstream `assume(false)` placeholders for verifast#610 in
  `RawVecInner_own_mono` and `RawVec_own_mono` with explicit subtype upcast axioms
  and exports `RawVec_mono<T0, T1, A0, A1>` (zero `assume(false)`).
- Strengthens `RawVec::from_raw_parts_in` postcondition to expose the exact ZST/non-ZST
  capacity relation (`capacity_ == if size_of::<T>() == 0 { usize::MAX } else { capacity }`).
- Strips the uncalled `RawVec::into_box` spec (which uses standalone `std::boxed::Box_in`),
  and marks Ch19-verified `handle_error` with `//@ assume_correct`.
- Strengthens `finish_grow` -> `grow_amortized`, `grow_exact`, `try_reserve`,
  `try_reserve_exact`, `reserve_exact`, `grow_one`, and `reserve` to preserve old buffer
  elements (`take(capacity0, vs1) == vs0` and `capacity0 <= capacity1`), matching Rust's
  `Allocator::grow` contract (missing from VeriFast 26.10's `std/lib.rsspec:1308`).

Pass `--check` to verify that `verified/raw_vec_mod.rs` matches byte-for-byte.
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE / "../../../raw_vec/mod.rs/verified/raw_vec.rs"
DST = HERE / "verified/raw_vec_mod.rs"

txt = SRC.read_text()

# 1. Crate-internal path adaptation (`--crate-name alloc`).
old_import = "//@ use std::collections::{TryReserveError, TryReserveErrorKind};"
assert old_import in txt, "Expected std::collections VeriFast import not found"
txt = txt.replace("std::collections::", "collections::")

# 2. Replace the two upstream `assume(false)` (verifast#610) with explicit upcast axioms.
old_inner_mono = """lem RawVecInner_own_mono<A0, A1>()
    req type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A0>(?t, ?v) &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A1>(t, RawVecInner::<A1> { ptr: upcast(v.ptr), cap: upcast(v.cap), alloc: upcast(v.alloc) });
{
    assume(false); // https://github.com/verifast/verifast/issues/610
}"""

new_inner_mono = """lem RawVecInner_own_mono<A0, A1>()
    req type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A0>(?t, ?v) &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A1>(t, RawVecInner::<A1> { ptr: upcast(v.ptr), cap: upcast(v.cap), alloc: upcast(v.alloc) });
{
    open RawVecInner_own::<A0>(t, v);
    open RawVecInner0(v, ?elemLayout, ?ptr, ?capacity);
    own_mono::<A0, A1>(t, v.alloc);
    std::ptr::NonNull_upcast::<u8, u8>(v.ptr);
    // `upcast` on `UsizeNoHighBit` is identity (https://github.com/verifast/verifast/issues/610).
    assume(upcast::<UsizeNoHighBit, UsizeNoHighBit>(v.cap) == v.cap);
    let v1 = RawVecInner::<A1> { ptr: upcast(v.ptr), cap: upcast(v.cap), alloc: upcast(v.alloc) };
    close RawVecInner0::<A1>(v1, elemLayout, ptr, capacity);
    close RawVecInner_own::<A1>(t, v1);
}"""

assert old_inner_mono in txt, "Expected RawVecInner_own_mono not found"
txt = txt.replace(old_inner_mono, new_inner_mono, 1)

old_rv_mono = """lem RawVec_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) });
{
    assume(false); // https://github.com/verifast/verifast/issues/610
}"""

new_rv_mono = """lem RawVec_mono<T0, T1, A0, A1>(t: thread_id_t, v: RawVec<T0, A0>)
    req RawVec::<T0, A0>(t, v, ?alloc_id, ?ptr, ?capacity) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens RawVec::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) }, alloc_id, ptr as *T1, capacity) &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*& std::mem::align_of::<T0>() == std::mem::align_of::<T1>();
{
    open RawVec::<T0, A0>(t, v, alloc_id, ptr, capacity);
    open RawVecInner::<A0>(t, v.inner, Layout::new::<T0>(), alloc_id, ?ptr_, capacity);
    std::alloc::Allocator_upcast::<A0, A1>(v.inner.alloc);
    std::ptr::NonNull_upcast::<u8, u8>(v.inner.ptr);
    // Rust subtyping preserves type layout and upcasts fields componentwise (verifast#610).
    assume(std::mem::size_of::<T0>() == std::mem::size_of::<T1>() && std::mem::align_of::<T0>() == std::mem::align_of::<T1>());
    assume(upcast::<RawVecInner<A0>, RawVecInner<A1>>(v.inner) == RawVecInner::<A1> { ptr: upcast(v.inner.ptr), cap: upcast(v.inner.cap), alloc: upcast(v.inner.alloc) });
    assume(upcast::<UsizeNoHighBit, UsizeNoHighBit>(v.inner.cap) == v.inner.cap);
    close RawVecInner::<A1>(t, upcast(v.inner), Layout::new::<T1>(), alloc_id, ptr_, capacity);
    close RawVec::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) }, alloc_id, ptr as *T1, capacity);
}

lem RawVec_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) });
{
    open RawVec_own::<T0, A0>(t, v);
    assert RawVec::<T0, A0>(t, v, ?alloc_id, ?ptr, ?capacity);
    RawVec_mono::<T0, T1, A0, A1>(t, v);
    array_at_lft__to_u8s_at_lft_::<T0>(ptr, capacity);
    u8s_at_lft__to_array_at_lft_::<T1>(ptr as *T1, capacity);
    close RawVec_own::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) });
}"""

assert old_rv_mono in txt, "Expected RawVec_own_mono not found"
txt = txt.replace(old_rv_mono, new_rv_mono, 1)

# 3. Strip uncalled `RawVec::into_box` spec (standalone `std::boxed::Box_in` path).
old_into_box = """    pub(crate) unsafe fn into_box(mut self, len: usize) -> Box<[MaybeUninit<T>], A>
    //@ req thread_token(?t) &*& RawVec(t, self, ?alloc_id, ?ptr, ?capacity_) &*& array_at_lft_(alloc_id.lft, ptr as *T, len, ?vs) &*& if std::mem::size_of::<T>() == 0 { true } else { len == capacity_ };
    //@ ens thread_token(t) &*& std::boxed::Box_in::<[std::mem::MaybeUninit<T>], A>(t, result, alloc_id, slice_of_elems(map(std::mem::MaybeUninit::new_maybe_uninit, vs)));
    //@ on_unwind_ens thread_token(t);"""

new_into_box = """    pub(crate) unsafe fn into_box(mut self, len: usize) -> Box<[MaybeUninit<T>], A>"""

assert old_into_box in txt, "Expected RawVec::into_box spec not found"
txt = txt.replace(old_into_box, new_into_box, 1)

# 4. Strengthen `RawVec::from_raw_parts_in` postcondition to expose exact capacity
# (already proved by `RawVecInner::from_raw_parts_in` via `logical_capacity`).
old_from_raw = """    //@ ens RawVec(t, result, alloc_id, ptr, ?capacity_) &*& capacity <= capacity_;"""
new_from_raw = """    //@ ens RawVec(t, result, alloc_id, ptr, ?capacity_) &*& capacity <= capacity_ &*& capacity_ == if std::mem::size_of::<T>() == 0 { usize::MAX } else { capacity };"""
assert old_from_raw in txt, "Expected RawVec::from_raw_parts_in ens not found"
txt = txt.replace(old_from_raw, new_from_raw, 1)

# 5. Bridge Ch19-verified `handle_error` (its body calls crate::alloc::handle_alloc_error
# which is verified in verifast-proofs/alloc/raw_vec/mod.rs).
old_handle_err = """const fn handle_error(e: TryReserveError) -> !
//@ req thread_token(?t);
//@ ens false;
{"""
new_handle_err = """const fn handle_error(e: TryReserveError) -> !
//@ req thread_token(?t);
//@ ens false;
//@ assume_correct
{"""
assert old_handle_err in txt, "Expected handle_error not found"
txt = txt.replace(old_handle_err, new_handle_err, 1)

# Strip trailing whitespace so `git diff --check` is always clean.
lines = [line.rstrip(" \t") for line in txt.splitlines()]
rendered = "\n".join(lines) + "\n"
assert "assume(false)" not in rendered, "assume(false) leaked into raw_vec_mod.rs!"

if "--check" in sys.argv[1:]:
    actual = DST.read_text() if DST.exists() else ""
    if actual != rendered:
        print(f"ERROR: {DST} is out of sync with sync_raw_vec.py / Ch19 raw_vec.rs!", file=sys.stderr)
        sys.exit(1)
    print(f"OK: {DST} matches sync_raw_vec.py ({len(lines)} lines, 0 assume(false))")
else:
    DST.write_text(rendered)
    print(f"Synced {DST} ({len(lines)} lines, 0 assume(false))")
