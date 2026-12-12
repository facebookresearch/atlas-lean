# Mean over one period

`periodMean T b = T⁻¹ * ∫₀ᵀ b`, Mathlib's interval average
`⨍ s in 0..T, b s` (`periodMean_eq_intervalAverage`). For `T = 0` Lean's convention `0⁻¹ = 0`
gives `0`.

## Sources

- Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604, Methods, "Mathematical results", Theorem 1 (the averages `(1/Tᵢ) ∫₀^{Tᵢ} βᵢ` in `A`).
