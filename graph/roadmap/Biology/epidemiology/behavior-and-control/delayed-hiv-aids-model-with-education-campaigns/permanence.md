# Permanence of the infection in the delayed HIV/AIDS model

Let the parameters `p` be
admissible (`Params.Admissible`) with `β₁ ≤ β₀`, `β₂ ≤ β₀` and `β₀ > 𝒟₀` (`Params.D₀`). Then there
is `m > 0` such that every solution `(S₀, S₁, S₂, Z, I)` (`Params.IsSolution`) whose initial state
with history `I` lies in the phase set `𝒳_u` (`Params.InPhaseSet`), with `S₀(0) > 0` and
`I > 0` on `[-u, 0]`, satisfies:

1. eventually `I(t) ≥ m`, so `liminf I ≥ m`, with `m` the same for all such solutions;
2. for every `δ > 0`, frequently as `t → ∞`,
   `I(t) ≥ μ (β₀ - 𝒟₀) / (𝒟₀ (β₀ + (q / η) γ)) - δ`, that is,
   `limsup I ≥ μ (β₀ - 𝒟₀) / (𝒟₀ (β₀ + (q / η) γ))`, with `γ = γ₀ + γ₁ + γ₂` (`Params.γ`).

The matching upper bound `limsup I ≤ (μ + d) (β₀ - 𝒟₀) / (𝒟₀ β₀)` for nonnegative solutions is
`Params.IsSolution.eventually_I_le_of_D₀_lt`.

## Sources

- D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, Theorem 1.6, (1.19) and (1.20), and Section 5, Lemma 5.1, (5.1).
