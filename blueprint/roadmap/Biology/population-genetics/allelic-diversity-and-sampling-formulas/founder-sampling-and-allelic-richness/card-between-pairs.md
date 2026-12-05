# The haplotype pairs counted by the IBD score

For `n` diploid individuals, the unordered
pairs of haplotypes of two different individuals, the pairs `s((k, h), (k', h'))` of
`betweenPairs n` with `k ≠ k'`, number `C(2n, 2) - n`: their number plus `n` is `C(2n, 2)`, the
number of unordered pairs of two different haplotypes among the `2 n`
(`Sym2.card_subtype_not_diag`), so that the subtraction is exact in `ℕ`. Moreover
`C(2n, 2) - n = 2 n (n - 1) = 4 C(n, 2)`. These identities hold for every `n`.

The IBD score is that of N. Nakatsuka, P. Moorjani, N. Rai et al., "The promise of discovering
population-specific disease-associated genes in South Asia", *Nature Genetics* 49 (2017),
1403–1407, Online Methods ("Phasing, IBD Detection, and IBD Score Algorithm"),
<https://doi.org/10.1038/ng.3917> (PMC5675555).
