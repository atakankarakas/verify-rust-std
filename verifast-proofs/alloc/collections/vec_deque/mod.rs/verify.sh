set -e -x

export VFVERSION=26.10

. ../../../../setup-verifast-home
if ! rustup toolchain list | grep -q '^nightly-2026-09-25'; then
  rustup toolchain install nightly-2026-09-25
fi

STAGE="$(mktemp -d)"
trap 'rm -rf "$STAGE"' EXIT

if [[ "$(uname)" == "Darwin" ]]; then
  SO_EXT="dylib"
else
  SO_EXT="so"
fi

rustc +nightly-2026-09-25 --edition 2021 --crate-type proc-macro --crate-name safety \
  -o "$STAGE/libsafety.$SO_EXT" safety_stub.rs

ALLOC_SRC="../../../../../library/alloc/src"
VF_ORIG="$VERIFAST_HOME/tests/rust/safe_abstraction/vec/original"

stage_tree() {
  set +x
  local dst="$1"
  mkdir -p "$dst/boxed" "$dst/collections" "$dst/raw_vec" "$dst/vec" "$dst/vec_deque"
  cp lib.rs "$dst/lib.rs"
  for f in alloc.rs borrow.rs boxed.rs fmt.rs intrinsics.rs macros.rs panicking.rs slice.rs str.rs string.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$VF_ORIG/$f" > "$dst/$f"
  done
  for f in "$VF_ORIG/boxed/"*.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$f" > "$dst/boxed/$(basename "$f")"
  done
  sed -e 's/CURRENT_RUSTC_VERSION/1.100.0/g' -e 's/pub mod vec_deque;/#[stable(feature = "rust1", since = "1.0.0")] pub use crate::vec_deque;/g' "$VF_ORIG/collections/mod.rs" > "$dst/collections/mod.rs"
  for f in "$ALLOC_SRC/collections/vec_deque/"*.rs; do
    base="$(basename "$f")"
    case "$base" in
      tests.rs|verify*.rs) ;;
      *) cp "$f" "$dst/vec_deque/$base" ;;
    esac
  done
  cp "$ALLOC_SRC/raw_vec/mod.rs" "$dst/raw_vec/mod.rs"
  for f in "$ALLOC_SRC/vec/"*.rs; do
    base="$(basename "$f")"
    case "$base" in
      verify*.rs) ;;
      *) cp "$f" "$dst/vec/$base" ;;
    esac
  done
  set -x
}

stage_tree "$STAGE/original"
cp original/vec_deque_mod.rs "$STAGE/original/vec_deque/mod.rs"

cp -a "$STAGE/original" "$STAGE/with-directives"
cp ../../../raw_vec/mod.rs/with-directives/raw_vec.rs "$STAGE/with-directives/raw_vec/mod.rs"

cp -a "$STAGE/with-directives" "$STAGE/verified"
cp verified/raw_vec_mod.rs "$STAGE/verified/raw_vec/mod.rs"
cp verified/vec_deque_mod.rs "$STAGE/verified/vec_deque/mod.rs"

RUSTC_ARGS="--crate-name alloc --edition 2024 --extern safety=$STAGE/libsafety.$SO_EXT"

verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/verified/lib.rs" > "$STAGE/vf.log" 2>&1 || { grep -E -A 16 "error(\[E[0-9]+\])?:|0 errors" "$STAGE/vf.log" | tail -n 55; echo "=== VF TAIL ==="; tail -n 15 "$STAGE/vf.log"; exit 1; }
grep -E "Verifying function .*vec_deque|0 errors found" "$STAGE/vf.log" || true
grep -q "^0 errors found" "$STAGE/vf.log"
for FN in \
  "vec_deque::index::wrap_index" \
  "vec_deque::index::WrappedIndex::as_index" \
  "vec_deque::VecDeque::<T, A>::ptr" \
  "vec_deque::VecDeque::<T, A>::capacity" \
  "vec_deque::VecDeque::<T, A>::len" \
  "vec_deque::VecDeque::<T, A>::is_empty" \
  "vec_deque::VecDeque::<T, A>::is_full" \
  "vec_deque::VecDeque::<T, A>::wrap_add" \
  "vec_deque::VecDeque::<T, A>::to_wrapped_index" \
  "vec_deque::VecDeque::<T, A>::wrap_sub" \
  "vec_deque::VecDeque::<T, A>::buffer_read" \
  "vec_deque::VecDeque::<T, A>::buffer_write" \
  "vec_deque::VecDeque::<T, A>::buffer_range" \
  "vec_deque::VecDeque::<T, A>::push_unchecked" \
  "vec_deque::VecDeque::<T, A>::push_front_unchecked" \
  "vec_deque::VecDeque::<T, A>::copy" \
  "vec_deque::VecDeque::<T, A>::copy_nonoverlapping" \
  "vec_deque::VecDeque::<T, A>::wrap_copy" \
  "vec_deque::VecDeque::<T, A>::copy_slice" \
  "vec_deque::VecDeque::<T, A>::handle_capacity_increase" \
  "vec_deque::VecDeque::<T, A>::abort_shrink" \
  "vec_deque::VecDeque::<T, A>::rotate_left_inner" \
  "vec_deque::VecDeque::<T, A>::rotate_right_inner" \
  "vec_deque::VecDeque::<T, A>::from_contiguous_raw_parts_in"; do
  grep -qF "Verifying function '$FN'" "$STAGE/vf.log" || { echo "MISSING VERIFIED FN: $FN"; exit 1; }
done

refinement-checker --ignore-directives --rustc-args "$RUSTC_ARGS" "$STAGE/original/lib.rs" "$STAGE/with-directives/lib.rs" > "$STAGE/rc1.log" 2>&1 || { tail -n 60 "$STAGE/rc1.log"; exit 1; }
refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/verified/lib.rs" > "$STAGE/rc2.log" 2>&1 || { tail -n 15 "$STAGE/rc2.log"; echo "=== RC2 CONTEXT ==="; python3 -c '
import re, sys
txt = open(sys.argv[1]).read()
m = re.search(r"basic block (\d+) in the original version.*basic block (\d+) in the verified version", txt)
if m:
    b1, b2 = m.group(1), m.group(2)
    parts = txt.split("======== Verified version ========")
    if len(parts) == 2:
        for label, part, b in [("ORIG", parts[0], b1), ("VERIF", parts[1], b2)]:
            mm = re.search(rf"(bb_{b}:\n.*?)(?=\nbb_\d+:|\n\}})", part, re.S)
            if mm: print(f"--- {label} bb_{b} ---\n" + mm.group(1))
' "$STAGE/rc2.log"; exit 1; }

if ! diff original/vec_deque_mod.rs "$ALLOC_SRC/collections/vec_deque/mod.rs"; then
  echo "::error title=VeriFast proof out of date::original/vec_deque_mod.rs differs from library/alloc/src/collections/vec_deque/mod.rs"
  false
fi
python3 sync_raw_vec.py --check
