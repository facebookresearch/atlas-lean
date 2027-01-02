# Cosine product modes for Neumann boxes

Let $d\ge1$ be an integer. On $B=\prod_{j=1}^{d}(0,a_j)$ with positive side lengths, impose zero normal derivative on each face. The eigenfunctions of $-\Delta$ can be chosen as

$$u_m(x)=\prod_{j=1}^{d}\cos(\pi m_j x_j/a_j),\qquad \lambda_m=\pi^2\sum_{j=1}^{d}m_j^2/a_j^2,\qquad m\in\{0,1,2,\ldots\}^d.$$

The functions are smooth on the closed box, have zero normal derivative on each face, and satisfy $-\Delta u_m=\lambda_m u_m$. They form an orthogonal basis of $L^2(B)$; the Neumann spectrum, the eigenvalues with multiplicity of the self-adjoint operator of the form $v\mapsto\int_B|\nabla v|^2$ on $H^1(B)$, has one entry for each index, including repeats. Zero indices are allowed separately in each coordinate. The all-zero index gives the constant mode at eigenvalue zero.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Sobolev space $H^1(U)$](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)

## Proof depends on

- [Neumann wavenumber on an interval](../../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/neumann-wavenumber.md): each cosine has second derivative minus its squared wavenumber times itself and first derivative zero at both ends; the zero wavenumber gives the constant factor.
- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): even extension to a circle of period twice the side length gives completeness of the interval cosine modes.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): apply the complete interval cosine expansions successively in each variable. Orthogonality to every product forces all iterated coefficients to vanish and hence the function to vanish almost everywhere on the box.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=374), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.2.2, separated Neumann modes (13.2.5)–(13.2.6), p. 364, and Theorem 13.2.2(ii), p. 365. For the coordinatewise Fourier expansion see §4.B, pp. 170–171; for separation on a rectangle and its higher-dimensional and Neumann extensions see §6.6.1, (6.6.2)–(6.6.11) and Remark 6.6.2(a,b), pp. 235–237.
- The formulas are stated here by Ivrii; their proof by separation of variables is posed as an exercise in §13.2.2, Exercise 13.2.1, p. 364.
