# Path in the `s`-dominator tree

`G.IsSDomTreePath s v L` says that the list `L` begins
with `s`, ends with `v`, and that each entry of `L` is the immediate `s`-dominator of the next
one (`L.IsChain (G.IsImmSDominator s)`). When every vertex of `G` is reachable from `s`, `L`
runs from the root `s` down to `v` in the `s`-dominator tree.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 2.
