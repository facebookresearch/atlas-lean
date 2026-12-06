# Existence and regular splitting of incomplete Cholesky for symmetric M-matrices

For any symmetric M-matrix and any symmetric sparsity pattern containing the diagonal, incomplete Cholesky factorization executes without zero or negative pivots and produces a convergent regular splitting.

Let $A \in \mathbb{R}^{n \times n}$ be a symmetric M-matrix (meaning $A = A^T$, $a_{ij} \le 0$ for all $i \ne j$, and $A$ is nonsingular with $A^{-1} \ge 0$ entrywise; equivalently, a symmetric Stieltjes matrix). Let $S \subseteq \{(i, j) : 1 \le i, j \le n\}$ be any symmetric index set containing the diagonal $\{(i, i) : 1 \le i \le n\}$. Then:

1. (**Breakdown-free existence**) there exist a unique lower triangular matrix $L$ with positive diagonal entries and $L_{ij} = 0$ for $(i, j) \notin S$, and a symmetric remainder $R$ with $R_{ij} = 0$ for $(i, j) \in S$ and $R_{ij} \ge 0$ for $(i, j) \notin S$, such that $A = L L^T - R$;
2. (**Regular splitting**) writing $M = L L^T$, the splitting $A = M - R$ is a regular splitting ($M$ is symmetric positive definite with $M^{-1} \ge 0$ entrywise and $R \ge 0$ entrywise), and the stationary iteration $M x_{k+1} = R x_k + b$ has spectral radius $\rho(M^{-1} R) < 1$.

In particular, zero-fill incomplete Cholesky $\mathrm{IC}(0)$ never breaks down on discrete Laplacians that are nonsingular symmetric M-matrices, such as the finite-difference or $P_1$-acute-triangulation Laplacians with Dirichlet conditions on a connected mesh. A singular one, such as the Neumann difference matrix with rows $(1, -1)$ and $(-1, 1)$, has a zero pivot.

## Depends on

- [Existence and uniqueness of the Cholesky factorization](../../../../LinearAlgebra/matrix-decompositions/cholesky-factorization/existence-and-uniqueness-of-the-cholesky-factorization.md)
- [A Z-matrix is a nonsingular M-matrix if and only if its inverse is nonnegative](../../stationary-iterative-methods/regular-splittings-and-m-matrices/z-matrix-is-a-nonsingular-m-matrix-iff-its-inverse-is-nonnegative.md)
- [Convergence of regular splittings](../../stationary-iterative-methods/regular-splittings-and-m-matrices/regular-splitting-convergence.md)

## Proof depends on

- [Existence and uniqueness of the Cholesky factorization](../../../../LinearAlgebra/matrix-decompositions/cholesky-factorization/existence-and-uniqueness-of-the-cholesky-factorization.md)
- [A Z-matrix is a nonsingular M-matrix if and only if its inverse is nonnegative](../../stationary-iterative-methods/regular-splittings-and-m-matrices/z-matrix-is-a-nonsingular-m-matrix-iff-its-inverse-is-nonnegative.md)
- [Convergence of regular splittings](../../stationary-iterative-methods/regular-splittings-and-m-matrices/regular-splitting-convergence.md)

## Sources

- [J. A. Meijerink and H. A. van der Vorst, An iterative solution method for linear systems of which the coefficient matrix is a symmetric M-matrix, *Math. Comp.* 31 (1977), 148–162](https://doi.org/10.1090/S0025-5718-1977-0438681-4), Section 2, Theorems 2.4 and 2.5, pp. 151–153.
- [Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003](https://doi.org/10.1137/1.9780898718003), Section 10.3.1, Theorem 10.2, pp. 303–304.
