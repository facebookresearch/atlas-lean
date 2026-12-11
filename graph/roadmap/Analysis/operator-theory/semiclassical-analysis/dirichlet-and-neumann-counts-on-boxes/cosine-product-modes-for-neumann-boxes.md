# Cosine product modes for Neumann boxes

On $B=\prod_{j=1}^{d}(0,a_j)$ with positive side lengths, impose zero normal derivative on each face. The eigenfunctions of $-\Delta$ can be chosen as

$$u_m(x)=\prod_{j=1}^{d}\cos(\pi m_j x_j/a_j),\qquad \lambda_m=\pi^2\sum_{j=1}^{d}m_j^2/a_j^2,\qquad m\in\{0,1,2,\ldots\}^d.$$

Zero indices are allowed separately in each coordinate. The all-zero index gives the constant mode at eigenvalue zero.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)

## Proof depends on

- [Neumann wavenumber on an interval](../../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/neumann-wavenumber.md)
- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): even extension to a circle of period twice the side length gives completeness of the interval cosine modes.
- [Completed Tensor Product](../../../hilbert-spaces/hilbert-tensor-products/completed-tensor-product.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=374), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.2.2, separated Neumann modes (13.2.5)–(13.2.6), p. 364, and Theorem 13.2.2(ii), p. 365.
