# Observed positive count in the model

For every batch `b`, cell `i`, gene `g`, cell type
`k` and count `y > 0`, writing `μ = exp(α g + β g k + ν b g + δ b i)`,
`P(Y_{big} = y | W_{bi} = k) = (1 - σ(γ₀ b + γ₁ b y)) f_NB(y; μ, φ b g)`.

## Sources

- Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047.
