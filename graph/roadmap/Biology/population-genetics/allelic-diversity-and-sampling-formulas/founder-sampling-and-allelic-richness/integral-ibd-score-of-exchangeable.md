# Expected IBD score of exchangeable haplotypes

Let `μ` be a measure on the outcomes `ω` of
sampling and IBD detection, for example a probability measure, under which the integrals are
expectations. For a sample of `n` diploid individuals, let `seg ω p` be the multiset of the genetic
lengths of the IBD segments that the unordered pair `p` of haplotypes shares at the outcome `ω`,
and `L ω p = windowedLength ℓmin ℓmax (seg ω p)` its windowed IBD length, the total length of the
segments whose length lies in `[ℓmin, ℓmax]`. Suppose that the `2 n` haplotypes are exchangeable as
far as these lengths go: for every permutation `σ` of the haplotypes, the random family
`p ↦ L ω (p.map σ)` of the windowed IBD lengths of the relabeled pairs has the same joint law
under `μ` as the family `p ↦ L ω p` (both almost everywhere measurable, for the product
σ-algebra on families). Let `p₀` be a pair of haplotypes of two different individuals
(`p₀ ∈ betweenPairs n`, which has `2 n (n - 1)` elements by `card_betweenPairs`, so that `n ≥ 2`)
whose windowed IBD length `L · p₀` is integrable. Then
every pair `p` of haplotypes of two different individuals has the same integral of `L · p` as `p₀`,
and the IBD score has that integral too. Under a probability measure this says
`E[IBD_n] = E[L p₀]`, the expected windowed IBD length common to these pairs.

The IBD score is that of N. Nakatsuka, P. Moorjani, N. Rai et al., "The promise of discovering
population-specific disease-associated genes in South Asia", *Nature Genetics* 49 (2017),
1403–1407, Online Methods ("Phasing, IBD Detection, and IBD Score Algorithm"),
<https://doi.org/10.1038/ng.3917> (PMC5675555).
