# Signal addition to Poisson log-linear counts by binomial thinning

**Signal addition to Poisson log-linear counts by binomial thinning** (Gerard 2020, Lemma 1,
Procedure 1 and Eqs. (12)–(15)). Let the count `Y g n` of gene `g` in sample `n` be
`Poisson(2 ^ θ g n)` with `Θ = μ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω`. Let `Π = σ.permMatrix ℝ` be the
permutation matrix of a permutation `σ` of the samples (so `(Π X₃) n = X₃ (σ n)`),
`Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ` the added signal, `e g = max_n Λ g n` its row maxima and
`Q = Λ - e 1_Nᵀ` the thinning exponents, and let the thinned count `Y' g n` satisfy
`Y' g n ∣ Y g n ~ Binomial(Y g n, 2 ^ q g n)`; that is, `(Y g n, Y' g n)` has joint law
`Poisson(2 ^ θ g n) ⊗ₘ binomialKernel (2 ^ q g n)`. Then `Y' g n ~ Poisson(2 ^ θ̃ g n)` with
`Θ̃ = (μ - e) 1_Nᵀ + B₁ X₁ᵀ + B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ + A Zᵀ + Ω`. The permutation `σ` is fixed, so
the conclusion holds conditionally on a permutation drawn independently of the counts.

Here the samples `N`, the design columns `P₁`, `P₂`, `P₃` and the surrogate variables `K` range
over finite types, and the genes `G` over any type.

## Sources

- D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21 (2020), 206 (PMC7245910), Eqs. (1), (2), (12)–(15), Lemma 1 and Procedure 1.
