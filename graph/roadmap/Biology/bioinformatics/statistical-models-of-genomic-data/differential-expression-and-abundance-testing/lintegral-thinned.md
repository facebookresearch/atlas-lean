# Thinning adds the signal to the log2 mean of any count law

**Thinning adds the signal to the log2 mean of any count law** (Gerard 2020, Note 1). Let
`Π = σ.permMatrix ℝ` be the permutation matrix of a permutation `σ` of the samples (so
`(Π X₃) n = X₃ (σ n)`), `Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ` the added signal, `e g = max_n Λ g n` its row
maxima and `Q = Λ - e 1_Nᵀ` the thinning exponents. Let `(Y g n, Y' g n)` have joint law
`ν g n ⊗ₘ binomialKernel (2 ^ q g n)` for s-finite laws `ν g n` on `ℕ` of any shape, and suppose
`log₂ E (Y g n) = θ g n`, that is `E (Y g n) = 2 ^ θ g n`, for
`Θ = μ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω`. Then `E (Y' g n) = 2 ^ θ̃ g n` for
`Θ̃ = (μ - e) 1_Nᵀ + B₁ X₁ᵀ + B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ + A Zᵀ + Ω`. Expectations are in `ℝ≥0∞`.

Here the samples `N`, the design columns `P₁`, `P₂`, `P₃` and the surrogate variables `K` range
over finite types, and the genes `G` over any type.

## Sources

- D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21 (2020), 206 (PMC7245910), Note 1 after Eq. (2).
