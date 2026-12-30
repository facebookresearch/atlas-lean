# Spatial analyticity of heat solutions on the line

Let $u:\mathbb R\times(0,\infty)\to\mathbb R$ be continuous, with $\partial_t u$, $\partial_x u$ and $\partial_x^2 u$ existing and continuous there, and satisfying $\partial_t u=\partial_x^2 u$. For each fixed $t>0$, the function $x\mapsto u(x,t)$ is real analytic on $\mathbb R$: near every $x_0\in\mathbb R$ it is represented by a convergent power series in $x-x_0$.

## Depends on

- [Partial derivative](../../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): analytic order in the real spatial variable.
- [A convergent local multilinear expansion](../../../../calculus-in-normed-spaces/analytic-maps/analytic-maps-on-normed-spaces/a-convergent-local-multilinear-expansion.md): analyticity at a point.

## Proof depends on

- [Interior smoothness of a classical heat solution on a cylinder](interior-smoothness-of-classical-heat-solutions-on-a-cylinder.md): smoothness near the closed rectangles used for the spatial derivatives.
- [Interior Cauchy estimates for heat solutions](interior-cauchy-estimates-for-heat-solutions.md): the first spatial derivative estimate, with $k=1$ and $\ell=0$.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): commutation of spatial and time derivatives in the interior.
- [A smooth compactly supported cutoff](../../../../calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md): the same on the open half-plane.
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): maxima on closed rectangles.
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Integral of a constant](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Outer measure of a Cartesian rectangle](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md): the area of a rectangle in space and time.
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the factorial comparison in the iteration.
- [Taylor's theorem with the Lagrange remainder](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): the spatial remainder at fixed time, on either side of the center.
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): decay of the terms of the geometric majorant.

## Expansion

- Check the spatial analyticity statement and its hypotheses against one of the notes below.

## Sources

- Dong-Ho Tsai, *PDE Teaching for Spring, 2023*, revised 3 June 2023, Remark 3.71, immediately after (139).
- Armin Schikorra (lectures), Julian Scheuer (notes), *Parabolic Partial Differential Equations*, version of 23 June 2017, §1.6, Theorems 1.6.1 and 1.6.2, pp. 22–24.
- Connor Mooney, *Parabolic PDE*, notes for talks at ETH Zürich in 2017, §2.3, (2) and Remark 4, p. 7.
