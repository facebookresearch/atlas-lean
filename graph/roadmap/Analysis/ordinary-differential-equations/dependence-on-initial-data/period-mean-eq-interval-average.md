# The period mean is the interval average over the period

For every real `T`,
`periodMean T b` is Mathlib's interval average `⨍ s in 0..T, b s = (T - 0)⁻¹ • ∫₀ᵀ b`.

## Sources

- Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604, Methods, "Mathematical results", Theorem 1 (the averages `(1/Tᵢ) ∫₀^{Tᵢ} βᵢ` in `A`).
