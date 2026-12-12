# Lemma 1: two predecessors

For an order `k ≥ 1`, a finite string `S` over an alphabet with
decidable equality and a node `P` of the compressed de Bruijn graph of order `k` of `S` other than
the start node (`P` does not contain the first `k` letters of `S`), `P` has at least two distinct
predecessors in the compressed graph exactly when the length-`k` prefix of the label `spell P` of
`P` is a left-maximal repeat of `S`.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, Lemma 1.
