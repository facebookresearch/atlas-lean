# Eventual bound on the infected class

Let the parameters be admissible
(`Params.Admissible`), let `(S₀, S₁, S₂, Z, I)` be a solution (`Params.IsSolution`) whose
components are nonnegative at every `t ≥ 0` and whose initial state with history `I` lies in
`𝒳_u` (`Params.InPhaseSet`), and let `β > 0` bound every transmission rate,
`β₀, β₁, β₂ ≤ β`. Then for every `δ > 0`, eventually `I(t) ≤ max (B / μ - (μ + d) / β) 0 + δ`.
With `Ī = limsup I`, this is `Ī (β Ī - (B / μ) (β - 𝒟₀)) ≤ 0` for `Ī ≥ 0`.

## Sources

- D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with education campaigns", arXiv:2101.05925v2 (2021), Section 3, Lemma 3.2, inequality (3.5).
