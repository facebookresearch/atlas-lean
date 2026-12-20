# Arc length under increasing reparametrization

Let $\gamma:[a,b]\to\mathbb C$ be a piecewise smooth path, and let $\tau:[c,d]\to[a,b]$ be increasing, onto and piecewise smooth. Then $\gamma\circ\tau$ has the same length as $\gamma$. In terms of the speeds of the two parametrizations, this says

$$
\int_c^d |(\gamma\circ\tau)'(u)|\,du
=\int_a^b |\gamma'(t)|\,dt,
$$

where each integral is summed over the smooth pieces.

## Depends on

- [Piecewise smooth path in the complex plane](piecewise-smooth-plane-path.md)
- [Length of a $C^1$ curve](../../../real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [Path Length](../../../../ComputerScience/heuristic-search-and-planning/robot-motion-planning/robust-feasibility/path-length.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): surjectivity of the parameter change.
- [Curve Reparameterization](../../../../ComputerScience/computational-geometry/curve-similarity/curve-reparameterization.md): the underlying endpoint-preserving change of parameter after rescaling to the unit interval; here the change is also piecewise smooth.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): applied to the real coordinate functions.

## Expansion

Attach the interval substitution rule used with the chain rule for the speed on each smooth piece.

## Related topics

- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md): the Lebesgue-integral substitution rule on the line.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §4.1, immediately before Proposition 4.1.3 and Definition 4.1.5, p. 62; §4.5, Exercise 4.5.9, p. 76; Appendix A, Theorem A.0.6, p. 158.
- Dan Romik, *Complex Analysis Lecture Notes*, May 14, 2020, §5, pp. 13–15: increasing changes of parameter for piecewise continuously differentiable curves and the length formula following Definition 2. Invariance of the arc-length integral is posed as an exercise in Exercise 5, p. 15 (take the integrand to be $1$).
- At the pinned Mathlib revision `fc4f59e577fe`, `Mathlib/Topology/EMetricSpace/BoundedVariation.lean`, `eVariationOn.comp_eq_of_monotoneOn` (lines 521–522) gives equality of variation under an increasing parameter change onto its image. On each smooth piece the variation is the speed integral (`MathlibExt/Analysis/Calculus/CurveLength.lean` on this PR’s base, `ContDiffOn.eVariationOn_Icc_eq_ofReal_integral_norm_derivWithin`, line 168); the interval additivity `eVariationOn.Icc_add_Icc` (Mathlib, same file, line 404) sums over a common subdivision.
