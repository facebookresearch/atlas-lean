# Dominator characterization of safe sequences for walk covers

Let `G` be an `s`-`t`
graph (`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex
is reachable from `s`, and every vertex reaches `t`), let `C : Set V` be a set of vertices, and
let `X` be a list of vertices. Then `X` is a `C`-safe sequence (`G.IsSafe s t C X`) if and only
if `X <+ G.extension s t v` for some vertex `v ∈ C`.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Section 3, Theorem 4.
