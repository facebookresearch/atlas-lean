# Adaptive dynamics of the vaccination game

When a fraction `ε` of the population plays `P`
and the rest plays `Q`, the uptake is `ε P + (1 - ε) Q`, and a `P`-strategist receives
`E(P, ε P + (1 - ε) Q)`. The adaptive dynamics is `Q̇ = adaptiveField r ε π Q`, where
`adaptiveField r ε π Q` is the fitness gradient `fitnessGradient s Q` of
`s Q P = E(P, ε P + (1 - ε) Q)`, the derivative of `P ↦ E(P, ε P + (1 - ε) Q)` at `P = Q`. It is
defined for all real `r`, `ε` and `Q` and every `π : ℝ → ℝ`; as `fitnessGradient` takes `deriv`, its
value is `0` where `P ↦ E(P, ε P + (1 - ε) Q)` is not differentiable at `Q`.

## Sources

- N. A. Balabanova and M. H. Duong, *Adaptive dynamics for individual payoff game-theoretic models of vaccination*, arXiv:2411.09519v3 (2024), Sections 2.2–2.3, eqs. (2.2)–(2.4) and (2.6).
