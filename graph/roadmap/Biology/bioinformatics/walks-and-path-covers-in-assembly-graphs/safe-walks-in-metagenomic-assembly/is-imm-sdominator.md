# Immediate `s`-dominator

`G.IsImmSDominator s u v` says that `u ≠ v`, that `u`
`s`-dominates `v`, and that every vertex `w ≠ v` that `s`-dominates `v` also `s`-dominates `u`.
When every vertex of `G` is reachable from `s`, this is the parent relation of the
`s`-dominator tree: `u` is the parent of `v`.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 2.
