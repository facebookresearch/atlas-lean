# Two-group model

**Two-group model** (Gerard 2020, Eqs. (3)–(4)). With no covariates, surrogate variables or
fixed design (`P₁`, `K` and `P₂` empty), the log2 means are `Θ = μ 1_Nᵀ + Ω`. Take one permuted
column `X₃ = x` with coefficient `B₃ = b` and the permutation matrix `Π = σ.permMatrix ℝ` of a
permutation `σ` of the samples, so the added signal is `Λ = b xᵀ Πᵀ` with
`Λ g n = b g * x (σ n)`, and let `e g = max_n Λ g n`. Then the thinned log2 means are
`Θ̃ = (μ - e) 1_Nᵀ + b xᵀ Πᵀ + Ω`.

Here the samples `N` range over a finite type and the genes `G` over any type.

## Sources

- D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21 (2020), 206 (PMC7245910), Eqs. (3)–(4).
