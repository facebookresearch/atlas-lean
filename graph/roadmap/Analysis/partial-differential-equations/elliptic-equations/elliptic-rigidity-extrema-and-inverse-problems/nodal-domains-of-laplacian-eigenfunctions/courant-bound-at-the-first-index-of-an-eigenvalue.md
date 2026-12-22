# Courant bound at the first index of an eigenvalue

Let $\Omega\subset\mathbb R^d$ be connected, bounded and smooth, with $d\ge2$. For the scalar Laplacian $-\Delta$ with homogeneous Dirichlet data on one boundary portion and homogeneous Robin data on the rest, order the eigenvalues nondecreasingly, starting at one and repeating each by its multiplicity. Let $k$ be the **first** index at which the eigenvalue $\lambda$ appears. Every nonzero real eigenfunction for $\lambda$ has at most $k$ nodal domains in $\Omega$. This holds for every vector of a repeated eigenspace, not just for selected members of an orthonormal eigenbasis.

## Depends on

- [One sign and simplicity at the lowest mixed eigenvalue](one-sign-and-simplicity-at-the-lowest-mixed-eigenvalue.md): the homogeneous Robin coefficient is constant and the normal points inward.
- [Nodal domains of a real Laplacian eigenfunction](nodal-domains-of-a-real-laplacian-eigenfunction.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Domain with `Cᵏ` boundary](../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)

## Proof depends on

- [Energy and mass of nodal pieces](energy-and-mass-of-nodal-pieces.md)
- [Rank–nullity theorem](../../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md): if there were $k+1$ nodal domains, combine pieces from just $k$ of them to get a nonzero vector orthogonal to the first $k-1$ modes.
- [Analytic elliptic regularity](../../analytic-elliptic-regularity.md): an eigenfunction supported away from the omitted open nodal domain must vanish everywhere by analytic continuation on the connected interior.

## Expansion

Attach the equality case in the variational principle on the orthogonal complement of the first $k-1$ modes used to turn the selected linear combination into a global eigenfunction, Theorem 13.3.4, p. 372.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=382), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.3.2, Theorem 13.3.4 and its concluding sentence about a multiple eigenvalue, p. 372; §13.1.2, constrained minimum in Theorem 13.1.4(iii), pp. 360–361.
- Pinned Mathlib: [AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Uniqueness.lean#L205-L208 "AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero") supplies the identity principle after interior analyticity is known, not the eigenfunction theorem.
