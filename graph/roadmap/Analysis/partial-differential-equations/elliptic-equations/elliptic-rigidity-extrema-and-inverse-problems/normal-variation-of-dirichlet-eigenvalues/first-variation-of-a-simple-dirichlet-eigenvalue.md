# First variation of a simple Dirichlet eigenvalue

Let $\lambda$ be a simple eigenvalue of the Dirichlet Laplacian $-\Delta$ on a bounded smooth domain $\Omega\subset\mathbb R^d$, and let $u$ be a corresponding nonzero real eigenfunction. Thus the space of solutions of $-\Delta u=\lambda u$ with zero boundary values is one-dimensional. If the boundary has smooth velocity $h\nu$ with $\nu$ the inward unit normal, write $\lambda=\lambda_n(\Omega)$ and $\dot\lambda=\left.\frac{d}{d\varepsilon}\lambda_n(\Omega_\varepsilon)\right|_{0}$. Then

$$\dot\lambda=\frac{\displaystyle\int_{\partial\Omega}h\,|\partial_\nu u|^2\,dS}{\displaystyle\int_\Omega |u|^2\,dx}.$$

The eigenfunction need not be normalized. The integral uses the signed inward speed on the original boundary, not the displacement of an interior material point.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Inward normal boundary displacement](inward-normal-boundary-displacement.md)
- [Dirichlet spectrum of an open set](../../../p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): here the normal derivative uses the inward normal.
- [Surface measure on the boundary](../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Euclidean Volume](../../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Linearization of a moving Dirichlet eigenpair](linearization-of-a-moving-dirichlet-eigenpair.md): the interior equation makes the volume integral equal to $-\dot\lambda\int_\Omega u^2\,dx$.
- [Green identity for the Dirichlet eigenfunction variation](green-identity-for-the-dirichlet-eigenfunction-variation.md)

## Expansion

Attach an independent justification of differentiability of a simple Dirichlet eigenpair under smooth domain motion; Ivrii’s proof of Theorem 13.1.8, p. 363, uses its first-order variation and does not establish that perturbation result.

## Related topics

- [Smooth Test Submodule mono](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/variational-laplace-eigenvalues-on-riemannian-ma/smooth-test-submodule-mono.md) and [Variational Eigenvalue antitone](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/variational-laplace-eigenvalues-on-riemannian-ma/variational-eigenvalue-antitone.md): comparison by inclusion of test spaces, rather than differentiating a simple eigenvalue.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=373), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.4, Theorem 13.1.8 and (13.1.9)–(13.1.12), p. 363; squared norm (13.1.1) and inward normal after (13.1.5), p. 359.
