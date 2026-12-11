# Update

Update at 0-based index `i`. Requires `i < a.n` to maintain the
invariant: `update1` at `i + 1` preserves the tree numNodes in range
(`array_update_spec_invar`), but an out-of-range update (e.g. `i = 0`
on an empty array) creates a node via `update1`'s `Leaf` case while
leaving the cached size `a.n` unchanged, breaking `invar`.
