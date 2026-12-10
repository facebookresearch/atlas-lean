# `s`-dominator ancestors and `t`-domination

Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), let `k` be a natural number, and let `u, v` be
vertices such that `u` is the `k`-th ancestor of `v` in the `s`-dominator tree
(`G.IsSDomAncestor s k u v`). Then the `k`-th iterated `t`-dominator tree parent
`G.domT t u k` of `u` `t`-dominates `v`, and if `v` `t`-dominates `u`, then
`v = G.domT t u k`.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 3, Lemma 1.
