# Immediate `t`-dominator

`G.IsImmTDominator t u v` says that `u ≠ v`, that `u`
`t`-dominates `v`, and that every vertex `w ≠ v` that `t`-dominates `v` also `t`-dominates `u`.
When every vertex of `G` reaches `t`, this is the parent relation of the `t`-dominator tree: `u`
is the parent of `v`.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 2.
