# Bochner–Martinelli reconstruction from the boundary and the barred derivative

Let $n\ge 1$ be an integer, $U\subseteq\mathbb C^n$ bounded and open with smooth boundary, and $f:\overline U\to\mathbb C$ smooth up to that boundary. For every interior point $z\in U$,

$$f(z)=\int_{\partial U}f(\zeta)\,\omega(\zeta,z)-\int_U\bar\partial f(\zeta)\wedge\omega(\zeta,z).$$

In the volume term write $\bar\partial f\wedge\omega=g\,dV$, where $dV$ is the standard oriented Euclidean volume form. The integral is the complex Lebesgue integral of $g$: the singularity has size at most $C\|\zeta-z\|^{1-2n}$ near $z$ and is integrable. The boundary is positively oriented; the integral of its pulled-back top form is taken componentwise. In particular, for the same up-to-boundary smooth data, if $f$ is holomorphic on $U$ then the boundary integral alone equals $f(z)$. This does not assert that the kernel produces a holomorphic function from arbitrary boundary values.

## Depends on

- [Trace](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/trace.md)
- [Integral of a compactly supported top form](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The Bochner–Martinelli differential form](bochner-martinelli-form.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Bar Deriv Along](../../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md): smooth boundary is locally given by a smooth defining function with nonzero differential.
- [Outward-first orientation of the boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/outward-first-boundary-orientation.md): this is the positive orientation on $\partial U$.

## Proof depends on

- [Exterior derivative of the weighted kernel away from its singularity](derivative-off-the-diagonal.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)
- [The Bochner–Martinelli kernel integrates to one on a centered sphere](unit-integral-on-centered-spheres.md)
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): for the small-sphere remainder in local coordinates.
- [Radial integrability on an open ball](../../../../../MeasureTheory/haar-measure/radial-integrability-on-an-open-ball.md): for the majorant $\|\zeta-z\|^{1-2n}$ in real dimension $2n$.
- [Dominated convergence along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for the shrinking-ball limit in the volume term.
- [Bar Deriv Along eq zero of differentiable At](../../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-eq-zero-of-differentiabl.md): all barred derivatives vanish for holomorphic data.

## Related topics

- [The Cauchy–Pompeiu formula](../cauchy-green-transform-bar-deriv.md): in one complex dimension the kernel is $d\zeta/(2\pi i(\zeta-z))$; for data supported inside $U$ the boundary term vanishes. The linked result is for compactly supported $C^1$ data on the plane.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.1, Theorem 5.1.1, pp. 157–159; the proof on p. 158 invokes integrability of the volume term, whose verification is posed as an exercise in Exercise 5.1.1 on that page; the nonholomorphic-kernel qualification is on pp. 159–160. Given the coefficient bound read off from the kernel, in real dimension $2n$, pinned Mathlib gives [local integrability below the dimension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Integral.lean#L110 "MeasureTheory.integrableOn_ball_of_norm_le_rpow").
