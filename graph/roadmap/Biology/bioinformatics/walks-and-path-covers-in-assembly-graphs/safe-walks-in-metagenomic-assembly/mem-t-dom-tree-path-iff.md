# Ancestors in the `t`-dominator tree are the `t`-dominators

Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), and let `u, v` be vertices. Then `u` is an
entry of the `t`-dominator tree path `G.tDomTreePath t v` if and only if `u` `t`-dominates `v`.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 2.
