# Energy identity with inward Robin and Dirichlet data

Let $D\subset\mathbb R^n$ be a connected bounded domain with smooth boundary. Write $\Gamma_-$ for the Dirichlet portion and $\Gamma_+$ for the Robin portion; boundary integrals are taken over these disjoint portions, disregarding their interface of surface measure zero. Let $u$ be a real classical solution, smooth up to the boundary, of $\Delta u-cu=f$ with $u=g$ on $\Gamma_-$ and $\partial_\nu u-\alpha u=h$ on $\Gamma_+$, where $\nu$ points **into** $D$. Assume $c$ and $f$ are real and continuous on $\overline D$, and that $g$, $\alpha$ and $h$ are bounded and continuous on their respective boundary portions. Then

$$-\int_D fu\,dx=\int_D (|\nabla u|^2+cu^2)\,dx+\int_{\Gamma_-}g\,\partial_\nu u\,dS+\int_{\Gamma_+}(\alpha u^2+hu)\,dS.$$

The unknown normal derivative on the Dirichlet portion is not replaced by Robin data.

## Depends on

- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md): the domain is connected in its subspace topology.
- [Has Smooth Boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): use the negative of the linked outward normal derivative.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Surface measure on the boundary](../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Stokes’ theorem for a smooth manifold with boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): apply the Euclidean divergence formula to $u\nabla u$; the outward boundary flux is $-u\partial_\nu u$. Substituting the two different boundary conditions gives the displayed terms.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=259), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.1.1, (7.1.1)–(7.1.3) and the energy calculation preceding (7.1.4), pp. 249–250; §7.2.1, (7.2.1)–(7.2.3) and Remark 7.2.1, p. 251. The calculation uses the divergence of $u\nabla u$, as in (7.2.3) with $w=u$.
