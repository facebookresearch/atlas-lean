# Backward stability and non-breakdown condition for Cholesky factorization

Cholesky factorization of a symmetric positive-definite matrix runs to completion without pivoting under Demmel's scaled minimum-eigenvalue criterion or Wilkinson's condition $20 n^{3/2} \cdot 1.06\, u \, \kappa_2(A) \le 1$, producing a factor with $O(n^2 u)$ normwise backward error and bounded element growth.

Let $A \in \mathbb{R}^{n \times n}$ be symmetric positive definite, and run Cholesky factorization in floating-point arithmetic with unit roundoff $u > 0$ satisfying $(n + 1) u < 1/2$ (which guarantees $0 < \gamma_{n+1} < 1$, where $\gamma_k = k u / (1 - k u)$). Let $D = \operatorname{diag}(a_{11}^{1/2}, \dots, a_{nn}^{1/2})$ and $H = D^{-1} A D^{-1}$.

1. (**Backward stability**) If Cholesky factorization completes without taking the square root of a nonpositive pivot, producing upper triangular $\hat{R} \in \mathbb{R}^{n \times n}$, then there exists a symmetric perturbation $\Delta A = \Delta A^T$ such that

$$
\hat{R}^T \hat{R} = A + \Delta A, \qquad |\Delta A| \le \gamma_{n+1} |\hat{R}^T| |\hat{R}|,
$$

and because $\|\hat{r}_i\|_2^2 \le a_{ii} / (1 - \gamma_{n+1})$ for each column $\hat{r}_i$ of $\hat{R}$, we have $\||\hat{R}^T| |\hat{R}|\|_F \le (1 - \gamma_{n+1})^{-1} \operatorname{tr}(A) \le n (1 - \gamma_{n+1})^{-1} \|A\|_2$, giving the normwise backward error

$$
\|\Delta A\|_2 \le \frac{\gamma_{n+1}}{1 - \gamma_{n+1}} \operatorname{tr}(A) \le \frac{n \gamma_{n+1}}{1 - \gamma_{n+1}} \|A\|_2.
$$

2. (**Sufficient non-breakdown conditions**) Cholesky factorization is guaranteed to succeed without breakdown under Demmel's scaled criterion $\lambda_{\min}(H) > n \gamma_{n+1} / (1 - \gamma_{n+1})$ (Higham, Theorem 10.7), and independently under Wilkinson's condition $20 n^{3/2} \cdot 1.06\, u \, \kappa_2(A) \le 1$, where $\kappa_2(A) = \|A\|_2 \|A^{-1}\|_2$ (Wilkinson, §2, (2.1)–(2.5), pp. 630–631, and Theorem 2, (3.4), p. 632, where $2^{-t_1} = 1.06 \cdot 2^{-t}$ and $2^{-t}$ is the bound on the rounding errors of the arithmetic model (2.1); Wilkinson states the theorem for a matrix whose entries are floating-point numbers).

## Depends on

- [The constant $\gamma_n$ of rounding error analysis](../gamma.md)
- [Existence and uniqueness of the Cholesky factorization](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/cholesky-factorization/existence-and-uniqueness-of-the-cholesky-factorization.md)

## Proof depends on

- [The constant $\gamma_n$ of rounding error analysis](../gamma.md)
- [Existence and uniqueness of the Cholesky factorization](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/cholesky-factorization/existence-and-uniqueness-of-the-cholesky-factorization.md)

## Sources

- [N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002](https://doi.org/10.1137/1.9780898718027), Chapter 10, Theorems 10.3, 10.5, and 10.7, pp. 196–201.
- [J. H. Wilkinson, *A priori error analysis of algebraic processes*, Proceedings of the International Congress of Mathematicians (Moscow, 1966), Mir, 1968, pp. 629–640](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1966.1/ICM1966.1.ocr.pdf), §2, (2.1)–(2.5), pp. 630–631, and Theorem 2, (3.4), p. 632.
