# Membership in a block

`InBlock i w x` holds for a vertex `read j r _` when either
`j = i` and `w` is the suffix of `r` of length `overlapLength A i`, or `j = i + 1` and `w` is the
prefix of `r` of that length, `r` being at least that long; it fails for the source and the sink.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm", Lemma 1 (the reads of `A_i ∪ A_{i+1}` that share an overlap).
