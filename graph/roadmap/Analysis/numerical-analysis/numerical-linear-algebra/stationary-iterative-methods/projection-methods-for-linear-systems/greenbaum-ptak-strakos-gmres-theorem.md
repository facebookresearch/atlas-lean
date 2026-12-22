# Greenbaum–Pták–Strakoš theorem on arbitrary GMRES convergence curves

Eigenvalues alone cannot determine GMRES convergence for general nonnormal matrices: for any prescribed nonincreasing positive residual curve and any prescribed nonzero spectrum, there exists a complex matrix realizing both simultaneously.

Let $n \ge 1$, let $f_0 \ge f_1 \ge \dots \ge f_{n-1} > 0$ be any nonincreasing sequence of positive numbers, and let $\lambda_1, \dots, \lambda_n \in \mathbb{C} \setminus \{0\}$ be any $n$ nonzero complex numbers (not necessarily distinct). Then there exist a nonsingular matrix $A \in \mathbb{C}^{n \times n}$ with eigenvalues $\lambda_1, \dots, \lambda_n$ and a right-hand side $b \in \mathbb{C}^n$ with $\|b\|_2 = f_0$ such that complex GMRES applied to $A x = b$ with $x_0 = 0$ produces residual norms

$$
\|r_k\|_2 = f_k \qquad \text{for every } k = 0, 1, \dots, n - 1
$$

(and $\|r_n\|_2 = 0$). In particular, GMRES can stagnate completely ($\|r_0\|_2 = \dots = \|r_{n-1}\|_2$) on a matrix whose eigenvalues are all equal to $1$, showing that nonnormal GMRES convergence analysis requires field-of-values, pseudospectra, or eigenvector-conditioning information beyond the spectrum.

## Depends on

- [GMRES iterate](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/is-gmresiterate.md)
- [The GMRES polynomial bound](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/rss-le-of-is-gmresiterate.md)
- [Krylov subspace](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/krylov.md)

## Proof depends on

- [The GMRES polynomial bound](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/rss-le-of-is-gmresiterate.md)

## Expansion

A complete decomposition requires separate pages for: (1) complex GMRES over $\mathbb{C}^n$ and its unitary invariance; (2) reduction of GMRES convergence to orthogonal projection of $b$ onto nested Krylov subspaces; (3) the unitary-plus-companion construction $A = B C B^{-1}$ with companion matrix $C$ having prescribed spectrum $\{\lambda_j\}$ and upper triangular $B$ with prescribed orthogonal column projections matching the residual jumps $\sqrt{f_{k-1}^2 - f_k^2}$; and (4) verification that $B$ is nonsingular whenever $f_{n-1} > 0$ and the exact GMRES residual norms equal $f_k$.

## Sources

- [A. Greenbaum, V. Pták, and Z. Strakoš, Any nonincreasing convergence curve is possible for GMRES, *SIAM J. Matrix Anal. Appl.* 17 (1996), 465–469](https://doi.org/10.1137/S0895479894275030), Theorem 2.1, p. 467.
