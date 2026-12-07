# Predecessors and left characters

For an order `k ≥ 1`, a finite string `S` over an
alphabet with decidable equality and a word `v` of length `k` that is not a prefix of `S` (so it
is not the first `k`-mer of `S`), the number of distinct predecessors of `v` in the de Bruijn graph
of order `k` of `S` is the number of distinct characters left of the occurrences of `v`.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, the `k`-mer counting step behind Lemma 1.
