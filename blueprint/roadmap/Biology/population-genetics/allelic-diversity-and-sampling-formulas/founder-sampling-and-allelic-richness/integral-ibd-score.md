# Expected IBD score

Let `μ` be a measure on the outcomes `ω` of sampling and IBD
detection, for example a probability measure, under which the integrals are expectations. For a
sample of `n ≥ 2` diploid individuals, let `seg ω p` be the multiset of the genetic lengths of the
IBD segments that the unordered pair `p` of haplotypes shares at the outcome `ω`. Suppose that for
every pair `p` of haplotypes of two different individuals (`p ∈ betweenPairs n`), the windowed IBD
length of `p`, the total length `windowedLength ℓmin ℓmax (seg ω p)` of the segments whose length
lies in `[ℓmin, ℓmax]`, is integrable with integral `c`, the same for every such pair. Then the IBD
score has integral `c`, whatever the sample size `n ≥ 2`. Under a probability measure this says
`E[IBD_n] = c`: the score is an unbiased estimate of the expected windowed IBD length `c` of a
pair of haplotypes of two different individuals.

The IBD score is that of N. Nakatsuka, P. Moorjani, N. Rai et al., "The promise of discovering
population-specific disease-associated genes in South Asia", *Nature Genetics* 49 (2017),
1403–1407, Online Methods ("Phasing, IBD Detection, and IBD Score Algorithm"),
<https://doi.org/10.1038/ng.3917> (PMC5675555).
