# Averaged modulation and reproduction number of a lockdown policy

Let `X ≥ 0`,
`Y ≥ 0` and `X + Y > 0`, and let `DC = X / (X + Y)`. The mean of `fpspModulation X Y βp βm`
over one period `X + Y` is `DC βp + (1 - DC) βm`, and the reproduction number of that mean,
`reproductionNumber (periodMean (X + Y) (fpspModulation X Y βp βm)) σ α`, equals
`DC * reproductionNumber βp σ α + (1 - DC) * reproductionNumber βm σ α`.

## Sources

- Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604, Results, the average mode `βᵢ* = DC βᵢ⁺ + (1 - DC) βᵢ⁻` after Eq. (3), and section "(i) The fast periodic switching policy (FPSP)" (the weighted average `R₀*`).
