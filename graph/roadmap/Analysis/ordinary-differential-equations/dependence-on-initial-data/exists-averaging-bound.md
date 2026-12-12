# Averaging estimate for periodically switched modulations

Let `f₀` and every `f i` be
`C¹`, and let `K ⊆ E` be compact and positively invariant for every family of modulations that
is admissible for `lo`, `hi`. Then there are `α₁ α₂ α₃ : ℝ → ℝ`, each strictly increasing and
nonnegative on `[0, ∞)`, with the following property. For all `x₀, y₀ ∈ K`, periods `T i > 0`,
an admissible family `β` with each `β i` `T i`-periodic, constants `βstar i ∈ [lo i, hi i]`,
every solution `x` with modulations `β` from `x₀`, every solution `y` with the constant
modulations `βstar` from `y₀`, every `t ≥ 0` and every `s ∈ [0, t]`,
`‖x s - y s‖ ≤ α₁ t * IC + α₂ t * P + α₃ t * A`, where `IC = ‖x₀ - y₀‖`, `P = ⨆ i, T i` and
`A = ⨆ i, |periodMean (T i) (β i) - βstar i|` (both suprema are `0` for an empty index type).

## Sources

- Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604, Methods, "Mathematical results", Theorem 1 and Eq. (11).
