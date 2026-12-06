# k-break on the circular breakpoint graph

For genomes on the vertex set `V` (involutions
of `V`: `v` and `X v` form an adjacency, a black edge, when `X v ≠ v`), `Y` is obtained from `X`
by one `k`-break: `Y` is an involution of `V` with no fixed point that differs from `X`, and there
is a set `S` of at most `2 k` vertices, closed under `X`, outside which `Y` agrees with `X`. The
adjacencies of `X` within `S`, at most `k` of them, are cut and their extremities are joined in a
new way.

## Sources

- M. A. Alekseyev and P. A. Pevzner, "Are there rearrangement hotspots in the human genome?", PLoS Comput. Biol. 3(11) (2007) e209, Results, Multi-break Rearrangements and Breakpoint Graphs (`k`-breaks). The source's `k`-breaks cut exactly `k` adjacencies, a `2`-break being a `3`-break that keeps its third adjacency; this definition allows at most `k`.
