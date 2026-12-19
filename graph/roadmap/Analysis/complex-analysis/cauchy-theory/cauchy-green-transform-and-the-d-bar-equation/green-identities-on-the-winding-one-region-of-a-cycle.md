# Green’s identities on the winding-one region of a plane cycle

Let $\Gamma$ be a plane cycle: a finite integer chain of piecewise $C^1$ paths equivalent, by integration against continuous functions, to an integer combination of closed paths. The paths are regular on their smooth pieces, up to the one-sided endpoints. Off its trace, assume the index $n(\Gamma;z)=(2\pi i)^{-1}\int_\Gamma (\zeta-z)^{-1}\,d\zeta$ takes only the values $0$ and $1$. Let $U$ be the set of points off the trace where this index is $1$.

If $P,Q$ are continuously differentiable on a neighborhood of $U\cup\operatorname{trace}(\Gamma)$, then, writing $z=x+iy$ and $dA=dx\,dy$,

$$\int_\Gamma P\,dx+Q\,dy=\int_U (Q_x-P_y)\,dA.$$

For complex-valued $F,G$ of the same real $C^1$ regularity on such a neighborhood, the complex-coordinate form is

$$\int_\Gamma F\,dz+G\,d\bar z=-2i\int_U\left(\frac{\partial G}{\partial z}-\frac{\partial F}{\partial\bar z}\right)dA.$$

Here $\partial_z=(\partial_x-i\partial_y)/2$ and $\partial_{\bar z}=(\partial_x+i\partial_y)/2$. The contour integrals are summed with the integer coefficients and orientations of the chain.

## Depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Cauchy-type integral of a continuous density](../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): the index uses the contour integral with constant density one; each summand is evaluated along its own trace.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): on a parametrized piece use $dz=\gamma^{\prime}(t)dt$ and $d\bar z=\overline{\gamma^{\prime}(t)}dt$; $dx,dy$ use the real and imaginary parts of the velocity.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the coefficients need one continuous real derivative, not holomorphy.
- [The Wirtinger derivative with respect to z̄](../../several-complex-variables/hartogs-extension-theorem/bar-deriv.md): in complex coordinates $\partial_{\bar z}=(\partial_x+i\partial_y)/2$ and $\partial_z=(\partial_x-i\partial_y)/2$.

## Proof depends on

- [First derivative of a Cauchy-type integral](../winding-numbers-of-closed-piecewise-c1-paths/first-derivative-of-a-cauchy-type-integral.md): the index is continuous off the compact trace. Since its values are zero and one there, it is locally constant.
- [Winding numbers vanish near infinity](../winding-numbers-of-closed-piecewise-c1-paths/eventually-winding-number-eq-zero.md): the cycle has zero index far from its trace. Thus the closure of its winding-one region together with the trace is compact.
- [Existence of smooth partitions of unity](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md): for the independent verification below, choose a smooth compactly supported cutoff in the neighborhood that equals one near this compact set.
- [The Cauchy–Pompeiu formula](cauchy-green-transform-bar-deriv.md): apply the whole-plane formula to the cutoff times a coefficient before integrating its values over the cycle. This starting formula is for compact support and is not the winding-region theorem.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): interchange area and path-parameter integration. The contour integral of the reciprocal kernel is the index times $2\pi i$ off the trace; the finite union of piecewise smooth path images has area zero.
- [Images of locally Lipschitz maps in higher dimension](../../../../MeasureTheory/geometric-measure-theory/null-images-of-differentiable-maps/add-haar-image-eq-zero-of-locally-lipsch.md): each piece of each path is Lipschitz from an interval into the plane, so the trace of the cycle has area zero and the index is defined almost everywhere.
- [Locally Integrable cauchy Green Kernel](locally-integrable-cauchy-green-kernel.md): the reciprocal kernel is locally integrable, which with the bounded compactly supported $\partial_{\bar z}H$ and the finite length of the paths gives the absolute integrability needed for Fubini.

## Related topics

- [Green's theorem](../../../real-functions/multivariable-calculus/integration-in-several-variables/greens-theorem.md): the simple-boundary version allows a vanishing tangent at subdivision points, unlike the regular-path convention here.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=114), v1.10 (November 5, 2026), §4.6.1, Theorem 4.6.1, printed p. 114. Both displayed formulas are stated there without proof; their equivalence is posed as an exercise in Exercise 4.6.1. The verification from the whole-plane kernel formula in the description is independent. For the cycle index see [§4.1, Definition 4.1.1 and Proposition 4.1.2, p. 94](https://www.jirka.org/ca/ca.pdf#page=94).
