# Integral curves of time-dependent vector fields

Let $E$ be a real normed space, $v:ℝ×E→E$ a time-dependent vector field, $S⊆ℝ$, and $γ:ℝ→E$ a curve. The curve is an integral curve on $S$ exactly when, for every $t∈S$, the vector $v(t,γ(t))$ is a derivative of $γ$ at $t$ within $S$.

## Idea

At an endpoint the condition tests the curve from times in the specified set, not from all nearby times. A constant curve is an example whenever the field vanishes at its position throughout the time set.

## Statements

- [An integral curve on a set of times](an-integral-curve-on-a-set-of-times.md) (`IsIntegralCurveOn`)

## In Mathlib

- [`IsIntegralCurveOn.comp_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/Transform.lean#L38 "IsIntegralCurveOn.comp_add") — Shifting the time parameter of an integral curve.
