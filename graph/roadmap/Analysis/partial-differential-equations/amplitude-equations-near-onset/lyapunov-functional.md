# Lyapunov functional for periodic amplitudes

Let $L>0$, $\varepsilon>0$ and let $I\subseteq\mathbb R$ be an open time
interval. Suppose $A:\mathbb R\times I\to\mathbb C$ is smooth,
$A(x+L,t)=A(x,t)$ for every $(x,t)$, and

$$
\partial_t A=\varepsilon A+\partial_x^2 A-|A|^2 A
$$

holds pointwise. For a smooth $L$-periodic profile $B:\mathbb R\to\mathbb C$
define

$$
F[B]=\int_0^L\left(|B'(x)|^2-\varepsilon |B(x)|^2
                 +\tfrac12 |B(x)|^4\right)\,dx.
$$

Then $t\mapsto F[A(\cdot,t)]$ is nonincreasing on $I$, with dissipation law

$$
\frac{d}{dt}F[A(\cdot,t)]=-2\int_0^L |\partial_t A(x,t)|^2\,dx\le0
\qquad(t\in I).
$$

## Depends on

- [Coordinate derivatives of real and imaginary parts](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Derivative of a one-variable function](../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Lebesgue measure on the line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Differentiation under a spatial integral](../viscous-dispersive-and-kinetic-evolution/inverse-cole-hopf-on-open-intervals/integral-has-deriv-at-time.md)
- [Smooth extension from a closed neighbourhood inside the space-time cylinder](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md)
- [Commutation of mixed partials](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Product rule in a normed algebra](../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Differentiation through conjugation](../../calculus-in-normed-spaces/frechet-derivatives/differentiation-and-involution/the-derivative-after-applying-an-involution.md)
- [Integration of a derivative on an interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Mean value theorem](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- M. C. Cross and P. C. Hohenberg, [*Pattern formation outside of equilibrium*](https://authors.library.caltech.edu/records/kpr6z-ndm09), *Reviews of Modern Physics* **65** (1993), 851–1112, §IV.A.1.a, pp. 875–876, (4.3), (4.8)–(4.10) and (4.13); §V.A.1.a(i), p. 892, (5.1a). This is the smooth periodic case, per unit transverse length for a profile independent of the transverse variable, with the coefficients scaled as in (4.13).
