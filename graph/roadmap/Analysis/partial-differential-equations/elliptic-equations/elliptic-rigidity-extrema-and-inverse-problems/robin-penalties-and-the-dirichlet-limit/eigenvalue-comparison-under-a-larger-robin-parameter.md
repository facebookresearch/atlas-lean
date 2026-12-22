# Eigenvalue comparison under a larger Robin parameter

Write $\lambda_k(\alpha,D)$ for the $k$-th eigenvalue of the mixed Laplacian with zero trace on $D$ and Robin parameter $\alpha$ on its complement, numbered from one with multiplicity. Fix the domain and $D$. If $\alpha\le\beta$ are real Robin coefficients on the same complementary part, then

$$\lambda_k(\alpha,D)\le\lambda_k(\beta,D)\qquad(k\ge1).$$

The comparison is for corresponding ordered eigenvalues and does not claim strict increase.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md)
- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)

## Proof depends on

- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md): the domain of trial functions is fixed, and the added boundary term $(\beta-\alpha)\int_R |Tu|^2\,dS$ is nonnegative.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=372), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.3, Theorem 13.1.6(i), p. 362, applied to the form (13.1.2), p. 359, and the trial-space formula (13.1.8), p. 361.
