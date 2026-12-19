# Backward stability of Householder QR factorization

Householder QR factorization in IEEE-model floating-point arithmetic computes an upper triangular factor $\hat{R}$ that is the exact $R$-factor of a columnwise $O(m n u)$ perturbation of $A$ with respect to an exact orthogonal matrix $\tilde{Q}$.

Let $A \in \mathbb{R}^{m \times n}$ with $m \ge n$, and perform Householder QR factorization in standard floating-point arithmetic with unit roundoff $u > 0$ satisfying $c m n u < 1$ (for a small universal constant $c$, with $\tilde{\gamma}_k = c k u / (1 - c k u)$). Let $\hat{R} \in \mathbb{R}^{m \times n}$ be the computed upper trapezoidal factor. Then there exist an exact orthogonal matrix $\tilde{Q} \in O(m)$ and a perturbation $\Delta A \in \mathbb{R}^{m \times n}$ such that

$$
A + \Delta A = \tilde{Q} \hat{R}, \qquad \|\Delta a_j\|_2 \le \tilde{\gamma}_{mn} \|a_j\|_2 \quad (1 \le j \le n), \qquad \|\Delta A\|_F \le \tilde{\gamma}_{mn} \|A\|_F,
$$

where $a_j, \Delta a_j$ denote the $j$-th columns of $A, \Delta A$. Moreover, if the orthogonal factor $\hat{Q} \in \mathbb{R}^{m \times m}$ is explicitly accumulated by applying the computed Householder reflectors to $I_m$, then $\|\hat{Q} - \tilde{Q}\|_F \le \sqrt{m}\, \tilde{\gamma}_{mn}$, so $\|\hat{Q}^T \hat{Q} - I_m\|_F = O(m^{3/2} n u)$ independently of the condition number of $A$. Unlike Gaussian elimination without pivoting, Householder QR needs no growth factor.

## Expansion

Statement prerequisites:

- [The constant $\gamma_n$ of rounding error analysis](../gamma.md)
- [QR factorization by Householder reflections](../../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/qr-factorization/qr-factorization-by-householder-reflections.md)
- [Is Householder Run](../../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/is-householder-run.md)

Proof prerequisites:

- [The constant $\gamma_n$ of rounding error analysis](../gamma.md)
- [Is Householder Run](../../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/is-householder-run.md)

## Sources

- [N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002](https://doi.org/10.1137/1.9780898718027), Chapter 19, Theorem 19.4 and Lemma 19.3, pp. 358–361.
