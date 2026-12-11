# Observed zero in the model

For every batch `b`, cell `i`, gene `g` and cell type `k`,
writing `μ = exp(α g + β g k + ν b g + δ b i)`,
`P(Y_{big} = 0 | W_{bi} = k) = f_NB(0; μ, φ b g) + ∑_{x ≥ 1} σ(γ₀ b + γ₁ b x) f_NB(x; μ, φ b g)`.

## Sources

- Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047.
