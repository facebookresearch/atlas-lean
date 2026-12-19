# Spectral sums over distinct matrix eigenvalues

Let $A=A^*$ be a complex $n\times n$ matrix, with distinct eigenvalues $\lambda_1,\ldots,\lambda_m$ and orthogonal projections $E_j$ onto the corresponding eigenspaces. For a Borel set $B\subseteq\mathbb R$ and a complex-valued Borel function $g$, the map $B\mapsto P_A(B)$ below is a projection-valued measure on $\mathbb C^n$, with spectral integral

$$P_A(B)=\sum_{\lambda_j\in B}E_j,\qquad g(P_A)=\sum_{j=1}^m g(\lambda_j)E_j.$$

In particular the integral of the identity function is $A$. For a vector $v\in\mathbb C^n$, the scalar mass of $B$ is $\mu_v(B)=\sum_{\lambda_j\in B}\|E_jv\|^2$. Each summand refers to an entire eigenspace, not to a particular choice of eigenvectors within it.

## Depends on

- [Projection-valued measures on a Hilbert space](../../spectral-measures-and-integrals/projection-valued-measures.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Orthogonal projection](../../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Spectral theorem for normal matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md): in orthonormal eigenvector coordinates, a Borel set selects precisely its eigenvalue blocks; orthogonality makes the squared norms add. For an arbitrary complex-valued Borel $g$, only its values at the finitely many eigenvalues enter, so the bounded simple function $\sum_j g(\lambda_j)1_{\{\lambda_j\}}$ gives the same integral.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=115), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.1, finite-dimensional examples (3.6), p. 100, and (3.24)–(3.25), p. 103; spectral integral for a simple function, (3.16)–(3.18), p. 102.
- Pinned Mathlib: [Matrix.IsHermitian.cfc_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/HermitianFunctionalCalculus.lean#L144 "Matrix.IsHermitian.cfc_eq") diagonalizes the matrix calculus for real-valued functions; it does not state the vector measure formula.
