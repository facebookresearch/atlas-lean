# Binomial log-likelihood and normalization of the coverage-matching weights

**Binomial log-likelihood and normalization of the coverage-matching weights** (Pan, Gong, Sun
and Luo 2021, Methods, "Assembly of haplotype fragments and gap filling"). Let `cᵢ cⱼ : Fin 2 → ℕ`
be the coverages of the alleles `a = 0` and `b = 1` of SNPs `sᵢ` and `sⱼ`, with
`pᵢˣ = cᵢ x / (cᵢ a + cᵢ b)`, and suppose that both alleles of `sᵢ` have positive coverage. Then:

1. under the relative phase `aa|bb`, in which `c(sⱼᵃ)` is binomial with `N = c(sⱼ)` trials and
   success probability `pᵢᵃ`, the logarithm of the probability of the observed coverage `c(sⱼᵃ)`
   is the log-likelihood `ℓ(aa|bb) = c(sⱼᵃ) log pᵢᵃ + c(sⱼᵇ) log pᵢᵇ` plus `log (N choose c(sⱼᵃ))`,
   which does not depend on the proportions: for every `p ∈ [0, 1]` with `p = pᵢᵃ`,
   `log (Bin(N, p) {c(sⱼᵃ)}) = log (N choose c(sⱼᵃ)) + ℓ(aa|bb)`;
2. if both alleles of `sⱼ` also have positive coverage, then for every threshold `τ`, the
   normalized weights `v` of the edges between `sᵢ` and `sⱼ`, when they are retained
   (`edgeWeights τ cᵢ cⱼ = some v`), sum to `1`.
