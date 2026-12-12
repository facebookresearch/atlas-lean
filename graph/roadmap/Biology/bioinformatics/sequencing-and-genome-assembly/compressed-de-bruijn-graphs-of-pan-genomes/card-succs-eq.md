# Successors and right characters

For an order `k ≥ 1`, a finite string `S` over an
alphabet with decidable equality and a word `u` of length `k` that is not a suffix of `S` (so it is
not the last `k`-mer of `S`), the number of distinct successors of `u` in the de Bruijn graph of
order `k` of `S` is the number of distinct characters right of the occurrences of `u`.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, the `k`-mer counting step behind Lemma 1.
