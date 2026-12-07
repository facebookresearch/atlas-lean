# The parent map of the `t`-dominator tree

Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), and let `u ≠ t` be a vertex. Then
`G.tParent t u` is the immediate `t`-dominator of `u`, and it is the only vertex `w` with
`G.IsImmTDominator t w u`.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 2.
