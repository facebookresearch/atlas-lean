# Lemma 1: two successors

For an order `k ≥ 1`, a finite string `S` over an alphabet with
decidable equality and a node `P` of the compressed de Bruijn graph of order `k` of `S` other than
the stop node (`P` does not contain the last `k` letters of `S`), `P` has at least two distinct
successors in the compressed graph exactly when the length-`k` suffix of the label `spell P` of `P`
is a right-maximal repeat of `S`.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, Lemma 1.
