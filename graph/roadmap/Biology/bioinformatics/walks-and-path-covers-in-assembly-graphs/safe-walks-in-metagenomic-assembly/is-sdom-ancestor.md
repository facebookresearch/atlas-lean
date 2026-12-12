# Ancestor in the `s`-dominator tree

For `k = 0`, `G.IsSDomAncestor s k u v` means
`u = v`; for `k + 1`, it means that `G.IsImmSDominator s u w` and `G.IsSDomAncestor s k w v`
for some vertex `w`. When every vertex of `G` is reachable from `s`, it says that `u` is the
`k`-th ancestor of `v` in the `s`-dominator tree.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Sections 2 and 3.
