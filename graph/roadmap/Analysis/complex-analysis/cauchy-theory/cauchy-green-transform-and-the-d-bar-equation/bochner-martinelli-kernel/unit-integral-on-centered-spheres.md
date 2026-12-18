# The Bochner–Martinelli kernel integrates to one on a centered sphere

Let $z\in\mathbb C^n$, $n\ge1$ and $r>0$. Give the Euclidean sphere $\partial B_r(z)$ its outward-first boundary orientation. Then

$$\int_{\partial B_r(z)}\omega(\zeta,z)=1.$$

## Depends on

- [Integral of a compactly supported top form](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)
- [The Bochner–Martinelli differential form](bochner-martinelli-form.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Trace](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/trace.md)
- [Outward-first orientation of the boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/outward-first-boundary-orientation.md): prepend an outward normal to a positively oriented tangent basis.

## Proof depends on

- [Stokes’ theorem for a smooth manifold with boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): on the sphere replace $\|\zeta-z\|^{-2n}$ by $r^{-2n}$, then apply Stokes separately to the real and imaginary parts of the resulting smooth numerator form on the whole ball.
- [Coordinate Wedge](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/coordinate-wedge.md): the derivative of each numerator term yields the ordered full wedge, hence $(2i)^n$ times the real volume form. The $n$ terms and $\operatorname{vol} B_r=\pi^n r^{2n}/n!$ give one.

## Expansion

Attach the real $2n$-dimensional ball volume $\pi^n r^{2n}/n!$ used to normalize the Stokes integral on p. 159.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.1, proof of Theorem 5.1.1, p. 159 (centered sphere integral and ball volume); orientation on p. 157. For the real ball volume, see pinned Mathlib’s [Euclidean ball measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean#L308 "EuclideanSpace.volume_ball") in dimension $2n$.
