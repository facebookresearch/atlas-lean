# Thinning adds the signal on the log scale

**Thinning adds the signal on the log scale** (Gerard 2020, Eqs. (12)–(14)). Let
`Θ = μ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω` be the log2 mean matrix, `Π = σ.permMatrix ℝ` the permutation
matrix of a permutation `σ` of the samples (so `(Π X₃) n = X₃ (σ n)`),
`Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ` the added signal, `e g = max_n Λ g n` its row maxima and
`Q = Λ - e 1_Nᵀ` the thinning exponents. Then
`Θ + Q = (μ - e) 1_Nᵀ + B₁ X₁ᵀ + B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ + A Zᵀ + Ω = Θ̃`.

Here the samples `N`, the design columns `P₁`, `P₂`, `P₃` and the surrogate variables `K` range
over finite types, and the genes `G` over any type.

## Sources

- D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21 (2020), 206 (PMC7245910), Eqs. (12)–(14).
