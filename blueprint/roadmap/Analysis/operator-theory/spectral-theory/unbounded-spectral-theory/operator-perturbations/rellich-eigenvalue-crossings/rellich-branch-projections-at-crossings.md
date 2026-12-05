# Analytic branch projections sum to the full eigenspace projection at a crossing

For a local finite-dimensional Rellich basis, let F(z) send a fixed orthonormal coordinate basis to v_j(z), and let E_j be its fixed coordinate projections. Then p_j(z)=F(z)E_jF(z)^-1 are holomorphic rank-one projections, sum to I, have pairwise zero products and commute with A(z). They are orthogonal for real z. For real t and any eigenvalue mu of A(t), its full orthogonal eigenspace projection is sum_(j:lambda_j(t)=mu) p_j(t). An individual p_j is a branch projection and need not be the full eigenspace projection at a crossing.

## Proof sketch

The basis map F is a finite sum of the holomorphic vectors v_j(z) multiplied by the fixed continuous coordinate functionals. It is pointwise holomorphic, hence operator-norm holomorphic by the checked operator theorem; its inverse is holomorphic. Coordinate projection identities give rank, partition and commutation after conjugation. On the real axis F is unitary, giving orthogonality. Diagonalization says the mu-eigenspace is exactly the span of coordinates whose diagonal entry equals mu; conjugating their coordinate-projection sum gives the final formula, including permanently repeated branches.

## Depends on

- [A finite Hermitian holomorphic family has analytic eigenvectors through crossings](finite-dimensional-rellich-unitary-diagonalization.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../bounded-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [A bounded inverse persists holomorphically](../bounded-holomorphy-and-graph-models/holomorphic-bounded-inverse.md)
- [Pointwise holomorphy of bounded operators implies operator-norm holomorphy](../bounded-holomorphy-and-graph-models/pointwise-holomorphic-operator-is-norm-holomorphic.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), II §6.1 Theorem 6.1, printed pp. 120–121, with the caution following Theorem 1.10/Remark 1.11 about coinciding eigenvalues; II §6.2 eigenvector construction, printed p. 122; direct coordinate-projection dictionary.
