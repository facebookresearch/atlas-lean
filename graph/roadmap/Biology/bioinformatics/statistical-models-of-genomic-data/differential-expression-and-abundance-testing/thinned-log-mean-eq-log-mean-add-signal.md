# The thinned counts follow the same model

**The thinned counts follow the same model** (Gerard 2020, Eq. (15)). Let
`Π = σ.permMatrix ℝ` be the permutation matrix of a permutation `σ` of the samples (so
`(Π X₃) n = X₃ (σ n)`), `Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ` the added signal and `e g = max_n Λ g n` its row
maxima. Then `Θ̃ = (μ - e) 1_Nᵀ + B₁ X₁ᵀ + B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ + A Zᵀ + Ω` equals
`μ̃ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω + Λ` with `μ̃ = μ - e`: the log-linear model
`μ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω` with a new intercept, plus the known added signal; the unknown `B₁`,
`A`, `Z` and `Ω` are unchanged.

Here the samples `N`, the design columns `P₁`, `P₂`, `P₃` and the surrogate variables `K` range
over finite types, and the genes `G` over any type.

## Sources

- D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21 (2020), 206 (PMC7245910), Eq. (15).
