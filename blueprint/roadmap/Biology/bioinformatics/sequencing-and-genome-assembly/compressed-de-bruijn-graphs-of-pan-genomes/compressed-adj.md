# Edges of the compressed de Bruijn graph

For an order `k`, a finite string `S` over an
alphabet with decidable equality and compressed nodes `P` and `Q`, there is an edge from `P` to `Q`
when the last `k`-mer of `P` and the first `k`-mer of `Q` form an edge of the de Bruijn graph of
order `k` of `S`.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Compressed de Bruijn graph" (a merged node has the predecessors of `u` and the successors of `v`).
