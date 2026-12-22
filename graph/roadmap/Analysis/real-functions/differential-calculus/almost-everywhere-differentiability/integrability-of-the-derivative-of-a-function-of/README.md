# Integrability of the derivative of a function of bounded variation

Let $a,b∈ℝ$ and suppose $f:ℝ→ℝ$ has bounded variation on the closed interval between $a$ and $b$, in either order. Its derivative function is Lebesgue integrable between those endpoints. At points where $f$ is not differentiable, Mathlib takes this derivative function to be zero.

## Idea

Bounded variation allows jumps as well as continuous changes. Integrability of the derivative does not say that its integral recovers the jumps.

## Statements

- [An integrable derivative on the interval between two endpoints](an-integrable-derivative-on-the-interval-between.md) (`BoundedVariationOn.intervalIntegrable_deriv`)
