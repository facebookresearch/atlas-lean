# Distinct factors of a collection of words

The length-$\ell$ factors of a collection
`X : Fin M → Fin N → α` are distinct if the map sending `(m, i)` to the factor
`MetaMathlibExt.Words.factorAt (X m) ℓ i _` on `Fin M × Fin (N + 1 - ℓ)` is injective: two
different occurrences, a word and a start, never carry the same factor, so `X` has no repeat of
length $\ell$.

## Sources

- Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*, arXiv:2201.05029 (2022), Section 3 (repeats $(m, i), (m', i')$ of length $\ell$ and "all $\ell$-segments are distinct").
