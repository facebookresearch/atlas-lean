# Mixed Laplacian eigenvalues by trial spaces

On a bounded smooth domain with Dirichlet part $D$ and Robin complement $R$, let $\lambda_k(\alpha,D)$ be the $k$-th eigenvalue of $-\Delta$ for the mixed energy form, listed in nondecreasing order with multiplicity from $k=1$. The boundary conditions on the regular parts are $u=0$ on $D$ and $\partial_\nu u-\alpha u=0$ on $R$ with **inward** unit normal $\nu$. For every $k\ge1$,

$$\lambda_k(\alpha,D)=\min_{\substack{L\subseteq V_D\\\dim L=k}}\ \max_{\substack{u\in L\\\|u\|_2=1}} Q_{\alpha,D}(u).$$

Here $L$ runs over linear subspaces of the energy domain, and the unit constraint is for the volume norm, not the boundary norm.

## Depends on

- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Normal Derivative](../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): negate the outward derivative for the stated inward convention.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)

## Proof depends on

- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md): any $k$-dimensional trial space contains a nonzero vector orthogonal to the first $k-1$ eigenfunctions; the first $k$ eigenfunctions themselves span a trial space attaining the upper bound.

## Expansion

Attach the successive constrained minimizers in Theorem 13.1.4(ii)–(iii), pp. 360–361, used to establish the trial-space formula (13.1.8).

## Related topics

- [Variational eigenvalue](../../p-lya-s-conjecture-on-laplacian-eigenvalues/variational-eigenvalue.md): the zero-based, fully Dirichlet min–max value has no Robin term.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=371), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.1, (13.1.1)–(13.1.5), p. 359; §13.1.2, Theorem 13.1.4(ii)–(iii), p. 360, and Corollary 13.1.5, (13.1.8), p. 361.
