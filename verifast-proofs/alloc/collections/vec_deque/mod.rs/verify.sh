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
  local dst="$1"
  mkdir -p "$dst/boxed" "$dst/collections/vec_deque" "$dst/raw_vec" "$dst/vec"
  cp lib.rs "$dst/lib.rs"
  for f in alloc.rs borrow.rs boxed.rs fmt.rs intrinsics.rs macros.rs panicking.rs slice.rs str.rs string.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$VF_ORIG/$f" > "$dst/$f"
  done
  for f in "$VF_ORIG/boxed/"*.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$f" > "$dst/boxed/$(basename "$f")"
  done
  sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$VF_ORIG/collections/mod.rs" > "$dst/collections/mod.rs"
  for f in "$ALLOC_SRC/collections/vec_deque/"*.rs; do
    base="$(basename "$f")"
    case "$base" in
      tests.rs|verify*.rs) ;;
      *) cp "$f" "$dst/collections/vec_deque/$base" ;;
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
}

stage_tree "$STAGE/original"
cp original/vec_deque_mod.rs "$STAGE/original/collections/vec_deque/mod.rs"

cp -a "$STAGE/original" "$STAGE/with-directives"
cp ../../../raw_vec/mod.rs/with-directives/raw_vec.rs "$STAGE/with-directives/raw_vec/mod.rs"

cp -a "$STAGE/with-directives" "$STAGE/verified"
cp verified/raw_vec_mod.rs "$STAGE/verified/raw_vec/mod.rs"
cp verified/vec_deque_mod.rs "$STAGE/verified/collections/vec_deque/mod.rs"

echo "=== VF_ORIG collections/mod.rs ==="
cat "$VF_ORIG/collections/mod.rs"
RUSTC_ARGS="--crate-name alloc --edition 2024 --extern safety=$STAGE/libsafety.$SO_EXT"

verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/verified/lib.rs" > "$STAGE/vf.log" 2>&1 || { grep -E "error:|Verifying function|0 errors" "$STAGE/vf.log" | tail -n 60; tail -n 30 "$STAGE/vf.log"; exit 1; }
grep -E "Verifying function .*vec_deque|0 errors found" "$STAGE/vf.log" || true
grep -q "^0 errors found" "$STAGE/vf.log"
for FN in   "collections::vec_deque::index::wrap_index"   "collections::vec_deque::index::WrappedIndex::as_index"   "collections::vec_deque::VecDeque::<T, A>::ptr"   "collections::vec_deque::VecDeque::<T, A>::buffer_read"   "collections::vec_deque::VecDeque::<T, A>::buffer_range"   "collections::vec_deque::VecDeque::<T, A>::from_contiguous_raw_parts_in"; do
  grep -qF "Verifying function '$FN'" "$STAGE/vf.log" || { echo "MISSING VERIFIED FN: $FN"; exit 1; }
done

refinement-checker --ignore-directives --rustc-args "$RUSTC_ARGS" "$STAGE/original/lib.rs" "$STAGE/with-directives/lib.rs" > /dev/null
refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/verified/lib.rs" > /dev/null

if ! diff original/vec_deque_mod.rs "$ALLOC_SRC/collections/vec_deque/mod.rs"; then
  echo "::error title=VeriFast proof out of date::original/vec_deque_mod.rs differs from library/alloc/src/collections/vec_deque/mod.rs"
  false
fi
