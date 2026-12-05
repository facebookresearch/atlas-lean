# Separated initial eigenvalues give smaller orthogonal spectral blocks

Let H be a finite-dimensional complex Hilbert space of dimension n, and let A(z) be operator-norm holomorphic near a real t0 and self-adjoint for real t. If A(t0) is not a scalar operator, then there are k>=2 real-centered resolvent circles whose closed disks are pairwise disjoint and associated projections P_j(z), locally holomorphic, with P_i(z)P_j(z)=0 for i≠j and sum_j P_j(z)=I. Each P_j(t) is orthogonal for real t; its fixed rank m_j satisfies 0<m_j<n.

## Proof sketch

Choose a fixed orthonormal basis and apply the normal-matrix spectral theorem to A(t0). Its distinct real eigenvalues have nonzero eigenspaces, with dimensions smaller than n. Choose small circles with pairwise disjoint closed disks around them. A bounded holomorphic family is a closed graph family with graph parameter maps S=I and T=A. The holomorphic Riesz theorem gives the moving projections and their fixed ranks. Riesz spectral decomposition identifies each initial range with the eigenspace at the enclosed eigenvalue, by restricting the initial self-adjoint operator to the orthogonal range and complement and using diagonalization. The disjoint-circle product theorem gives P_iP_j=0, so Q=sum P_j is a projection. The initial eigenspaces exhaust H, hence Q(t0)=I. Locally ||I-Q||<1; Neumann inversion makes Q invertible, and Q^2=Q then gives Q=I. Real-axis orthogonality follows from the real-centered Riesz theorem.

## Depends on

- [Holomorphic bounded-operator families](../bounded-holomorphy-and-graph-models/bounded-holomorphic-operator-family.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [Finite-dimensional vector space](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../bounded-operators/hilbert-adjoint-operator.md)
- [The Riesz spectral projection on a resolvent circle](../riesz-projections-and-eigenvalue-variation/riesz-spectral-projection.md)

## Proof depends on

- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../../../../hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [Spectral theorem for normal matrices](../../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)
- [Separated Riesz projections vary holomorphically](../riesz-projections-and-eigenvalue-variation/holomorphic-riesz-projections.md)
- [The Riesz contour operator is a projection](../riesz-projections-and-eigenvalue-variation/riesz-projection-idempotent.md)
- [A real-centered Riesz circle of a self-adjoint operator gives an orthogonal projection](../unitary-transport-and-rellich-crossings/self-adjoint-riesz-projection-orthogonal.md)
- [Neumann-series inversion for bounded operators](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/bounded-operator-neumann-series.md)
- [Riesz projections for disjoint closed disks have zero products](../riesz-projections-and-eigenvalue-variation/disjoint-riesz-circle-products.md)
- [The Riesz projection separates the operator spectra](../riesz-projections-and-eigenvalue-variation/riesz-spectral-decomposition.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), II §1.4 formulas (1.16)–(1.19), group projection and fixed-rank statements, printed pp. 67–68; II §6.1 reduction paragraph, printed p. 121; explicit disjoint-contour and close-complete-projection argument.
