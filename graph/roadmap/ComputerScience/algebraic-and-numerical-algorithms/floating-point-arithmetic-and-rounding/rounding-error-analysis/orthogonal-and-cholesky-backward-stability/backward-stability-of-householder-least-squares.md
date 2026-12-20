# Backward stability of Householder QR for linear least squares

Solving a full-rank linear least-squares problem $\min_x \|Ax - b\|_2$ via Householder QR factorization and back substitution is normwise backward stable, unlike the normal equations whose stability degrades quadratically with $\kappa_2(A)$.

Let $A \in \mathbb{R}^{m \times n}$ ($m \ge n$) have full column rank $n$ and let $b \in \mathbb{R}^m$. Suppose $\hat{x} \in \mathbb{R}^n$ is computed in floating-point arithmetic with unit roundoff $u$ by Householder QR factorization of $A$, application of the computed Householder reflectors to $b$ to form $\hat{c} = \operatorname{fl}(\hat{Q}^T b)$, and triangular back substitution on the leading $n \times n$ upper triangular block $\hat{R}_1 \hat{x} = \hat{c}_1$. Assuming $\hat{R}_1$ is nonsingular and $c m n u < 1$, there exist $\Delta A \in \mathbb{R}^{m \times n}$ and $\Delta b \in \mathbb{R}^m$ such that $\hat{x}$ is the exact least-squares solution to

$$
\min_{x \in \mathbb{R}^n} \|(A + \Delta A) x - (b + \Delta b)\|_2,
$$

with normwise backward error bounds

$$
\|\Delta A\|_F \le \tilde{\gamma}_{mn} \|A\|_F, \qquad \|\Delta b\|_2 \le \tilde{\gamma}_{mn} \|b\|_2.
$$

## Depends on

- [Backward stability of Householder QR factorization](backward-stability-of-householder-qr.md)
- [The constant $\gamma_n$ of rounding error analysis](../gamma.md)
- [Least squares via QR factorization](../../../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/linear-least-squares/rss-le-iff-of-qr.md)

## Proof depends on

- [Backward stability of Householder QR factorization](backward-stability-of-householder-qr.md)
- [Backward error of floating-point back substitution](../exists-add-mul-vec-eq-of-is-fl-upper-sol.md)
- [Least squares via QR factorization](../../../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/linear-least-squares/rss-le-iff-of-qr.md)

## Sources

- [N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002](https://doi.org/10.1137/1.9780898718027), Chapter 20, Theorem 20.3, pp. 385–386.
