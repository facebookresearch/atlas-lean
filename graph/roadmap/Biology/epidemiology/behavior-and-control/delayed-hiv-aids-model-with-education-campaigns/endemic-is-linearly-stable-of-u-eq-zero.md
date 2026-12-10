# Linear stability of the endemic equilibrium without delay

Let the parameters `p` be
admissible (`Params.Admissible`) with no delay, `u = 0`, and suppose
`(q / η) (β₁ γ₁ + β₂ γ₂) ≤ 𝒟₀ (𝒟₀ + (q / η) γ)` with `𝒟₀` the critical death rate
(`Params.D₀`) and `γ = γ₀ + γ₁ + γ₂` (`Params.γ`). Write `p_b` for the parameters `p` with `β₀`
replaced by `b`. Then there is `β₀,max ∈ (𝒟₀, ∞]` such that:

1. for every `b` with `𝒟₀ < b < β₀,max`, every endemic equilibrium of `p_b` (an equilibrium
   `(s₀, s₁, s₂, z, i)` with `i > 0`, `Params.IsEquilibrium`) is linearly stable
   (`Params.IsLinearlyStable`); for such `b` there is exactly one
   (`Params.existsUnique_endemicEquilibrium`);
2. if `β₀,max = b` is finite, then `p_b` has an endemic equilibrium that is not linearly stable.

## Sources

- D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, Theorem 1.5 with condition (1.18), proved in Section 4.
