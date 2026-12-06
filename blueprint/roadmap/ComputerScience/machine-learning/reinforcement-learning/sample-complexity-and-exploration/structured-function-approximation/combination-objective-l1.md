# Objective of a linear combination of base models in `‖·‖₁` form

Let `P⋆` and `R⋆`
be the transition and reward laws of the true model, `P^k` and `R^k` those of the base
models, all of them probability measures, let `φ : S × A → Δ_{d-1}` be a feature map into
the probability simplex and let `W ∈ 𝒲₀`. The objective at `W` is
`sup_{(s, a)} (‖P⋆(· | s, a) - P^W(· | s, a)‖₁ + ‖R⋆(· | s, a) - R^W(· | s, a)‖₁)`, where
`P^W` and `R^W` are the laws of `M(W)` (`combinedLaw`) and `‖ν₁ - ν₂‖₁` is twice
`totalVariationDist ν₁ ν₂` for probability measures.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, Eqs. (1)–(2), which write the norms as `‖·‖₁`.
