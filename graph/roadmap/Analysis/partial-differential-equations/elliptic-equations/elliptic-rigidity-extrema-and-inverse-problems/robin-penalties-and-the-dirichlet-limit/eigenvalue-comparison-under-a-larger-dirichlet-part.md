# Eigenvalue comparison under a larger Dirichlet part

Write $\lambda_k(\alpha,D)$ for the $k$-th mixed Laplacian eigenvalue, in nondecreasing order with multiplicity starting at one. Fix $\Omega$ and the real Robin coefficient $\alpha$. If $D_1\subseteq D_2$ are Dirichlet parts of the same boundary, with the Robin condition on the complement in each problem, then

$$\lambda_k(\alpha,D_1)\le\lambda_k(\alpha,D_2)\qquad(k\ge1).$$

Here the spatial domain does not change: only the set on which zero trace is imposed grows.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md)
- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)

## Proof depends on

- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md): the stronger trace constraint shrinks the class of trial spaces; on that smaller domain the two forms agree since the trace vanishes on the newly fixed portion.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=372), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.3, Theorem 13.1.6(ii), p. 362; constraints (13.1.3)–(13.1.5), p. 359, and (13.1.8), p. 361.
