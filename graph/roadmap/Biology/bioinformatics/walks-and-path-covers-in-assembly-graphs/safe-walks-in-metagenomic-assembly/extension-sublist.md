# Walks through a vertex contain its extension

Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), let `w` be a walk of `G` from `s` to `t`, and
let `v` be an entry of `w`. Then `G.extension s t v <+ w`.

## Sources

- F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via Dominators", arXiv:2511.19153 (2025), Appendix B, proof of Theorem 4.
