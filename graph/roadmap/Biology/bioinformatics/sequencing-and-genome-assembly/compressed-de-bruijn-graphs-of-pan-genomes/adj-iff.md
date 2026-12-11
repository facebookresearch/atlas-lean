# Edges are consecutive occurrences

For an order `k`, a finite string `S` over an alphabet
with decidable equality and words `u` and `v`, there is an edge `(u, v)` in the de Bruijn graph of
order `k` of `S` exactly when `u = S[i..i+k-1]` and `v = S[i+1..i+k]` for some zero-based `i`
with `i + k < |S|`.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Compressed de Bruijn graph".
