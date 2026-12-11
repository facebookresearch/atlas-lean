# Library-size model

**Library-size model** (Gerard 2020, Eqs. (6)–(8)). Take the model
`Θ = μ 1_Nᵀ + B₁ X₁ᵀ + 1_G zᵀ + Ω` (one surrogate variable `z` with coefficients `1_G`), a
permutation `σ` of the samples with permutation matrix `Π = σ.permMatrix ℝ` (so
`(Π x₃) n = x₃ (σ n)`), and add signal with the fixed design `x₂` with coefficients `1_G` and the
permuted design `[X₃ x₃]` with coefficients `[B₃ 1_G]`: `Λ = 1_G x₂ᵀ + [B₃ 1_G] [X₃ x₃]ᵀ Πᵀ`, with
row maxima `e g = max_n Λ g n`. Then
`Θ̃ = μ̃ 1_Nᵀ + B₁ X₁ᵀ + B₃ X₃ᵀ Πᵀ + 1_G (z + x₂ + Π x₃)ᵀ + Ω` with `μ̃ = μ - e`: besides the signal
`B₃ X₃ᵀ Πᵀ` and the intercept shift, every log2 mean of sample `n` gains `x₂ n + x₃ (σ n)`, a
change of its library size.

Here the samples `N` and the design columns `P₁`, `P₃` range over finite types, and the genes `G`
over any type.

## Sources

- D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21 (2020), 206 (PMC7245910), Eqs. (6)–(8).
