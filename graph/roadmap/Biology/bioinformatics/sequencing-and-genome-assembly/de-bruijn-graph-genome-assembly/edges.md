# Edges of the de Bruijn graph of complete genomes

For a finite set `S` of strings and
`k : ℕ`, the edges `(u, v)` of the de Bruijn graph `G(S, k)`: those for which some `(k + 1)`-mer
`w` of a string of `S` has prefix `u = w.dropLast` and suffix `v = w.tail`. They are the edges
`kmerEdge w` of the de Bruijn multigraphs `deBruijnEdges (k + 1) s` of the strings `s` of `S`,
each pair taken once, so `G(S, k)` is a simple graph and the union of the graphs `G(s, k)`.

## Sources

- I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032, arXiv:1602.05856, Section 2.
