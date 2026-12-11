# Signal addition to negative binomial mixture counts by binomial thinning

**Signal addition to negative binomial mixture counts by binomial thinning** (Gerard 2020,
Procedure 1 with the mixture generalization of Lemma 1). Let `Y g n` have the mixture law
`∑ i, w i • NB(φ i g, 2 ^ Θᵢ g n)` with weights `w i ∈ [0, ∞]`, sizes `φ i g > 0` and a log2 mean
matrix `Θᵢ` for each component. Let `Π = σ.permMatrix ℝ` be the permutation matrix of a
permutation `σ` of the samples (so `(Π X₃) n = X₃ (σ n)`), `Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ` the added
signal, `e g = max_n Λ g n` its row maxima and `Q = Λ - e 1_Nᵀ` the thinning exponents, and let
`Y' g n ∣ Y g n ~ Binomial(Y g n, 2 ^ q g n)`. Then `Y' g n` has the mixture law
`∑ i, w i • NB(φ i g, 2 ^ (Θᵢ + Q) g n)`: the weights and sizes are kept and every component's
log2 mean gains `Q`. For log-linear components `Θᵢ = μᵢ 1_Nᵀ + B₁ X₁ᵀ + A Zᵀ + Ω` this is
`logMean_add_thinningExponent` componentwise.

Here the samples `N` and the design columns `P₂`, `P₃` range over finite types, and the genes `G`
and the mixture index `ι` over any types. The hypothesis on each pair `(Y g n, Y' g n)` is its
joint law under `P`, `(∑ i, w i • NB(φ i g, 2 ^ Θᵢ g n)) ⊗ₘ binomialKernel (2 ^ q g n)`, for
every gene and sample.

## Sources

- D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21 (2020), 206 (PMC7245910), Note 1, Lemma 1 and Procedure 1; after Lemma 1 the main text places its generalization to mixtures of negative binomial distributions in Additional file 1, Section S1.2.
