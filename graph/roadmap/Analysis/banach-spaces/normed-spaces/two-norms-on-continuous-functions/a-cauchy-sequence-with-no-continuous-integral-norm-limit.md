# A Cauchy sequence with no continuous integral-norm limit

On $[0,2]$ consider the continuous functions

$$
r_n(x)=\min\{1,\max\{0,1+n(x-1)\}\},\qquad n=1,2,\ldots .
$$

These functions form a Cauchy sequence for the norm $\|f\|_2=(\int_0^2|f(x)|^2\,dx)^{1/2}$, but there is no $g\in C([0,2];\mathbb C)$ with $\|r_n-g\|_2\to0$. In particular the continuous functions on this interval are not complete in the integral norm.

## Depends on

- [Integral inner product on continuous functions](integral-inner-product-on-continuous-functions.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Normed vector space](../normed-space.md)
- [Pairwise distances on sufficiently late tails](../../../../Topology/metric-spaces/the-metric-cauchy-criterion/pairwise-distances-on-sufficiently-late-tails.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Infimum of the reciprocals of positive integers](../../../../SetTheory/number-systems/archimedean-property-of-the-real-line/reciprocal-infimum.md)
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Lebesgue measure of a half-open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)
- [Monotonicity of a nonnegative integral under almost inclusion](../../../harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/set-integral-comparison-under-almost-inclusion.md)
- [Strict comparison of interval integrals](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/strict-comparison-of-interval-integrals.md)
- [A continuous map sends the closure of a set into the closure of its image](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-image-of-closure.md)

## Expansion

Attach the Cauchy estimate for the ramps and the exclusion of a continuous representative of their step-function limit in the example (0.52), §0.3, p. 24.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=36), 2nd ed., AMS Graduate Studies in Mathematics 157, §0.3, p. 24, example (0.52) and the paragraph directly following it; §0.4, p. 26, opening observation.
