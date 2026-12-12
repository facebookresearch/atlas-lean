# Averaging estimate for the switched SIR model

Let `α ≥ 0`, `σ ≥ 0` and `N > 0`, and
let `lo`, `hi` be any bounds. There are `α₁ α₂ α₃ : ℝ → ℝ`, each strictly increasing and
nonnegative on `[0, ∞)`, such that for all `x₀, y₀ ∈ sirSimplex N`, a period `T 0 > 0`, a
modulation `β 0` admissible for `lo`, `hi` and `T 0`-periodic, a constant
`βstar 0 ∈ [lo 0, hi 0]`, every solution `x` with modulation `β` from `x₀`, every solution `y`
with the constant modulation `βstar` from `y₀` (drift `sirDrift α`, input field
`sirTransmission σ N`), every `t ≥ 0` and every `s ∈ [0, t]`,
`‖x s - y s‖ ≤ α₁ t * ‖x₀ - y₀‖ + α₂ t * P + α₃ t * A`, with `P = ⨆ i, T i` and
`A = ⨆ i, |periodMean (T i) (β i) - βstar i|`.

## Sources

- Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604, Methods, "Mathematical results", Theorem 1 and Eq. (11), for the SIR model of Eq. (2).
