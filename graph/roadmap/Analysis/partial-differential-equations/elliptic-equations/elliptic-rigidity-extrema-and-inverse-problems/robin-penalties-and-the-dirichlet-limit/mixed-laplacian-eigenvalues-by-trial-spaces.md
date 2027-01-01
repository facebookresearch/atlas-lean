# Mixed Laplacian eigenvalues by trial spaces

On a bounded smooth domain with Dirichlet part $D$ and Robin complement $R$, let $\lambda_k(\alpha,D)$ be the $k$-th eigenvalue of $-\Delta$ for the mixed energy form, listed in nondecreasing order with multiplicity from $k=1$. The boundary conditions on the regular parts are $u=0$ on $D$ and $\partial_\nu u-\alpha u=0$ on $R$ with **inward** unit normal $\nu$. For every $k\ge1$,

$$\lambda_k(\alpha,D)=\min_{\substack{L\subseteq V_D\\\dim L=k}}\ \max_{\substack{u\in L\\\|u\|_2=1}} Q_{\alpha,D}(u).$$

Here $L$ runs over linear subspaces of the energy domain, and the unit constraint is for the volume norm, not the boundary norm.

## Depends on

- [Dimension of a finite-dimensional vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): negate the outward derivative for the stated inward convention.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Basis of a vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)

## Proof depends on

- [Trial-space bound for half-line spectral projections](../../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/trial-space-bound-for-half-line-spectral-projections.md)
- [Rank–nullity theorem](../../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md): any $k$-dimensional trial space contains a nonzero vector orthogonal to the first $k-1$ eigenfunctions; the first $k$ eigenfunctions themselves span a trial space attaining the upper bound.
- [Successive constrained minima for mixed Laplacian eigenvalues](successive-constrained-minima-for-mixed-laplacian-eigenvalues.md)
- [Maximum energy on the first mixed Laplacian eigenfunction span](maximum-energy-on-the-first-mixed-laplacian-eigenfunction-span.md)

## Related topics

- [Variational eigenvalue](../../../p-lya-s-conjecture-on-laplacian-eigenvalues/variational-eigenvalue.md): the zero-based, fully Dirichlet min–max value has no Robin term.

## Sources

- Victor Ivrii, [*Partial Differential Equations*, §§13.1.1–2, pp. 359–361](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=369), University of Toronto APM346, 7 June 2021 snapshot, gives the mixed energy, the successive constrained minima (Theorem 13.1.4) and the eigenfunction-span trial space. Corollary 13.1.5, (13.1.8), prints the trial-space formula for a $C^1$ class; the page uses the finite-energy space of the preceding proof. The lower-bound dimension argument requires orthogonality to the first $k-1$ modes.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed., §4.5, Theorem 4.15(i), pp. 141–142](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=153), for the lower bound on a $k$-dimensional trial space in the quadratic-form domain: if every nonzero vector there has Rayleigh quotient below a threshold, the spectral subspace below that threshold has dimension at least $k$.
