# Approximation error of a linear combination of base models in `‖·‖₁` form

The
infimum over `W ∈ 𝒲₀` of `combinationObjectiveL1`, the source's
`θ = min_{W ∈ 𝒲₀} sup_{(s, a)} (‖P⋆(· | s, a) - P^W(· | s, a)‖₁ +
‖R⋆(· | s, a) - R^W(· | s, a)‖₁)`; the infimum is over the subtype `↥(combinationParams
K d)` and is `0` when `𝒲₀` is empty.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, Eqs. (1)–(2), which write the infimum as a minimum over the parameter set `𝒲`.
