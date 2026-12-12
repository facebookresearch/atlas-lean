# Signal addition in the two-group model

**Signal addition in the two-group model** (Gerard 2020, Eqs. (3)–(4)). For a permutation
`σ` of the samples, let `Λ g n = b g * x (σ n)` be the two-group signal of a group indicator `x`
(`x n ∈ {0, 1}`, both groups nonempty), `e g = max_n Λ g n` its row maxima and `Q = Λ - e 1_Nᵀ`
the thinning exponents. If `Y g n ~ Poisson(2 ^ (μ g + Ω g n))` and
`Y' g n ∣ Y g n ~ Binomial(Y g n, 2 ^ q g n)`, then
`Y' g n ~ Poisson(2 ^ (μ g - max (b g) 0 + b g * x (σ n) + Ω g n))`: the thinned counts follow the
two-group model with log2 fold change `b g` between the groups.

Here the samples `N` range over a finite type and the genes `G` over any type. The hypothesis on
each pair `(Y g n, Y' g n)` is its joint law under `P`,
`Poisson(2 ^ (μ g + Ω g n)) ⊗ₘ binomialKernel (2 ^ q g n)`, for every gene and sample.

## Sources

- D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21 (2020), 206 (PMC7245910), Eqs. (3)–(4), Lemma 1 and Procedure 1.
