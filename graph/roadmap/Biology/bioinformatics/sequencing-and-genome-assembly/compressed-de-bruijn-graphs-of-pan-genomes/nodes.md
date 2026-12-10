# Nodes of the de Bruijn graph of a string

For an order `k` and a finite string `S` over an
alphabet with decidable equality, the nodes of the de Bruijn graph of order `k` of `S` are the
distinct `k`-mers of `S`: the words `S[i..i+k-1]` (zero-based) for `i + k ≤ |S|`.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Compressed de Bruijn graph".
