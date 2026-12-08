# Existence and uniqueness of the `t`-dominator tree path

Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), let `v` be a vertex and `L` a list of
vertices. Then `L` begins with `v`, ends with `t`, and lists after each entry its immediate
`t`-dominator (`G.IsTDomTreePath t v L`) if and only if `L = G.tDomTreePath t v`.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 2.
