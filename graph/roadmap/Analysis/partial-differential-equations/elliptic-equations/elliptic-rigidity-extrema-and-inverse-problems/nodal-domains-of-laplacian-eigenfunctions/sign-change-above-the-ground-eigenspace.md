# Sign change above the ground eigenspace

For the scalar Laplacian on a connected bounded smooth domain with zero Dirichlet data on one boundary portion and homogeneous Robin data on the complement, list the eigenvalues from $\lambda_1$ upward with multiplicity. Every nonzero real eigenfunction associated with $\lambda_j$ for $j\ge2$ assumes both positive and negative values in the interior.

## Depends on

- [One sign and simplicity at the lowest mixed eigenvalue](one-sign-and-simplicity-at-the-lowest-mixed-eigenvalue.md): the homogeneous Robin coefficient is constant and the normal points inward.
- [Domain with `Cᵏ` boundary](../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [One sign and simplicity at the lowest mixed eigenvalue](one-sign-and-simplicity-at-the-lowest-mixed-eigenvalue.md): simplicity makes $\lambda_j$ distinct from $\lambda_1$, and the mixed eigenfunctions for these two values are orthogonal in $L^2(\Omega)$.
- [Analytic elliptic regularity](../../analytic-elliptic-regularity.md): neither eigenfunction vanishes on an interior open set, so one sign for both would make their product nonzero with one sign on an open set.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=381), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.3.1, Corollary 13.3.2 immediately after Theorem 13.3.1, p. 371; $L^2$ orthogonality in Theorem 13.1.4(iii), p. 360.
- Pinned Mathlib: [AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Uniqueness.lean#L205-L208 "AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero") supplies the identity principle after interior analyticity is known, not the eigenfunction theorem.
