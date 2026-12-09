# Signal addition to negative binomial log-linear counts by binomial thinning

**Signal addition to negative binomial log-linear counts by binomial thinning** (Gerard 2020,
Procedure 1 with the negative binomial generalization of Lemma 1). Let `Y g n` be negative
binomial with size `φ g > 0` and mean `2 ^ θ g n`, where `Θ = μ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω`. Let
`Π = σ.permMatrix ℝ` be the permutation matrix of a permutation `σ` of the samples (so
`(Π X₃) n = X₃ (σ n)`), `Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ` the added signal, `e g = max_n Λ g n` its row
maxima and `Q = Λ - e 1_Nᵀ` the thinning exponents, and let
`Y' g n ∣ Y g n ~ Binomial(Y g n, 2 ^ q g n)`. Then `Y' g n` is negative binomial with the same
size `φ g` and mean `2 ^ θ̃ g n`, where
`Θ̃ = (μ - e) 1_Nᵀ + B₁ X₁ᵀ + B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ + A Zᵀ + Ω`.

Here the samples `N`, the design columns `P₁`, `P₂`, `P₃` and the surrogate variables `K` range
over finite types, and the genes `G` over any type. The hypothesis on each pair `(Y g n, Y' g n)`
is its joint law under `P`, `negBinomialMeasure (φ g) (2 ^ θ g n) ⊗ₘ binomialKernel (2 ^ q g n)`,
for every gene and sample.

## Sources

- D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21 (2020), 206 (PMC7245910), Note 1, Lemma 1 and Procedure 1; after Lemma 1 the main text places its generalization to negative binomial distributions in Additional file 1, Section S1.2.
