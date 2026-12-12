# Edges of the de Bruijn graph of a string

For an order `k`, a finite string `S` over an
alphabet with decidable equality and words `u` and `v`, there is an edge `(u, v)` when `u` and `v`
occur consecutively in `S`: some `(k + 1)`-mer `w` of `S` has `u` as its first `k` letters and `v`
as its last `k` letters (the edge `kmerEdge w` of the de Bruijn multigraph
`deBruijnEdges (k + 1) S`), that is, `u = S[i..i+k-1]` and `v = S[i+1..i+k]` for some `i`
(`adj_iff`). A mere overlap of `k - 1` letters does not make an edge.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Compressed de Bruijn graph".
