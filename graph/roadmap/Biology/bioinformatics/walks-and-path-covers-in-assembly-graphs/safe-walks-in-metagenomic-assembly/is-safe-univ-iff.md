# Safe sequences for covers of all vertices

Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), and let `X` be a list of vertices. Then `X` is
safe for walk covers of all vertices (`G.IsSafe s t Set.univ X`) if and only if
`X <+ G.extension s t v` for some vertex `v`.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 3, Theorem 1.
