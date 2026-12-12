# Eventual upper bound on the infected class when `β₀ > 𝒟₀`

Let the parameters be
admissible (`Params.Admissible`) with `β₁, β₂ ≤ β₀` and `β₀ > 𝒟₀` (`Params.D₀`), and let
`(S₀, S₁, S₂, Z, I)` be a solution (`Params.IsSolution`) whose components are nonnegative at
every `t ≥ 0` and whose initial state with history `I` lies in `𝒳_u` (`Params.InPhaseSet`).
Then for every `δ > 0`, eventually `I(t) ≤ (μ + d) (β₀ - 𝒟₀) / (𝒟₀ β₀) + δ`; that is,
`limsup I ≤ (μ + d) (β₀ - 𝒟₀) / (𝒟₀ β₀)`.

## Sources

- D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, Theorem 1.6, upper bound in (1.19), proved from Lemma 3.2.
