# Sequences with the same `L`-mers have the same read likelihood

If two sequences `s'` and
`s` have the same length and `kmers L s'` is a permutation of `kmers L s`, then
`readLikelihood L s' R = readLikelihood L s R` for every list `R` of words.

## Sources

- G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection "Ukkonen's condition", Theorem 1, whose conclusion is that the likelihood of observing the reads is the same under the two sequences.
