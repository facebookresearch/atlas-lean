# Ibd Score

The **IBD score** of a sample of `n` diploid individuals, whose `2 n` phased haplotypes are
`(k, h) : Fin n × Fin 2`, the haplotype `h` of individual `k`. For each unordered pair `p` of
haplotypes, `seg p` is the multiset of the genetic lengths of the segments identical by descent
(IBD) that the two haplotypes share, and the windowed IBD length of `p` is the total length of
those segments whose length lies in the window `[ℓmin, ℓmax]`. The IBD score is the sum of the
windowed IBD lengths of the unordered pairs `s((k, h), (k', h'))` of haplotypes of two different
individuals, `k ≠ k'`, divided by `C(2n, 2) - n`. The values of `seg` at the other pairs, a
haplotype with itself or the two haplotypes of one individual, do not enter. The denominator is
the number of pairs in the sum (`card_betweenPairs`, `choose_two_sub_eq_card`), so that the score
is their mean windowed IBD length (`ibdScore_eq_sum_div_card`); for `n ≤ 1` there is no such pair
(`card_betweenPairs`: their number is `2 n (n - 1)`), the denominator is `0`, and the score is `0`
by Lean's convention `x / 0 = 0`. The source measures genetic lengths in centimorgans and takes
the window `[3, 20]` cM.

## Sources

- N. Nakatsuka, P. Moorjani, N. Rai et al., "The promise of discovering population-specific disease-associated genes in South Asia", *Nature Genetics* 49 (2017), 1403–1407, main text and Online Methods ("Phasing, IBD Detection, and IBD Score Algorithm"), <https://doi.org/10.1038/ng.3917> (PMC5675555).
