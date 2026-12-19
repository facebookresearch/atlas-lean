# Boundary term for gradient and divergence energy

On a smooth bounded domain $\Omega\subset\mathbb R^n$, let the smooth field $u:\overline\Omega\to\mathbb R^n$ satisfy $-\alpha\Delta u-\beta\nabla(\operatorname{div}u)=0$ in $\Omega$, where $\alpha,\beta$ are real constants. Let variations $\eta$ vanish on the fixed part of $\partial\Omega$ and let $\Gamma$ be a relatively open free patch of $\partial\Omega$. With $\nu$ the **inward** unit normal, put

$$T=\alpha\,\partial_\nu u+\beta(\operatorname{div}u)\nu,\qquad \partial_\nu u=Du\,\nu.$$

For variations supported away from the rest of the boundary the remaining first variation is $-\int_\Gamma T\cdot\eta\,dS$. If the trace of $\eta$ is arbitrary on $\Gamma$, stationarity forces $T=0$ there.

## Depends on

- [Gradient and divergence energy of a vector field](gradient-and-divergence-energy-of-a-vector-field.md)
- [Is Outward Unit Normal](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md): the inward normal here is the negative of the linked outward unit normal.
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Surface measure on the boundary](../../../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on

- [Interior equation for gradient and divergence energy](interior-equation-for-gradient-and-divergence-energy.md): remove the bulk term only after imposing the interior equation.
- [Stokes’ theorem for a smooth manifold with boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): the outward flux of the same product field is $\eta\cdot(\alpha Du+\beta(\operatorname{div}u)I)(-\nu)=-T\cdot\eta$. Only the free patch contributes.
- [Extension lemma for smooth functions](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): if a component of $T$ is nonzero at a free point, take an ambient cutoff equal to one close to that point and supported where the component keeps its sign, away from the fixed boundary. Its square times the corresponding constant vector gives an admissible trace.
- [Integral of a compactly supported top form](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md): in a smooth boundary chart $dS$ has positive area density, so the localized component has a nonzero integral. In boundary dimension zero this is the contribution of the selected endpoint.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=322), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.2, Example 10.4.2(b), (10.4.15)–(10.4.16), p. 312; inward normal in (10.3.3), p. 307, and free portion (10.4.1)–(10.4.3), p. 310.
