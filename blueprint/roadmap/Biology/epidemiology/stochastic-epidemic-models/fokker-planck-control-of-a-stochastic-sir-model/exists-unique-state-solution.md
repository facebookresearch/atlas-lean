# Existence, uniqueness and nonnegativity of the state

**Existence, uniqueness and nonnegativity of the state** (Parkinson and Roy,
Proposition 2.1). Let `Ω ⊆ ℝ²` be a bounded Lipschitz domain (`IsBoundedLipschitzDomain`), let
`T > 0`, let the squared noise intensities `σsq` be jointly twice continuously differentiable in
`(x, w)` (`ContDiff ℝ 2` for each component), let `c > 0`, let `U` be a control whose components
are almost everywhere strongly measurable on `(0, T)`, with `|U t i| ≤ C` for `t ∈ [0, T]` and
`σⱼ²(x, U(t)) ≥ c` for `x ∈ Ω`, `t ∈ [0, T]` and every `j`, and let `f₀ ∈ L²(Ω)`. Then the
Fokker–Planck system for `U` has a weak solution `f` (`IsStateSolution`), with `f(t) ≥ 0` almost
everywhere in `Ω` for every `t ∈ [0, T]` when `f₀ ≥ 0` almost everywhere in `Ω`, and every weak
solution `g` for the same data has `g(t) = f(t)` almost everywhere in `Ω` for every
`t ∈ [0, T]`.

## Sources

- C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics", arXiv:2601.20181, Section 2, Proposition 2.1.
