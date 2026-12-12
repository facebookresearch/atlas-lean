# Backward stability of Householder QR factorization

Householder QR factorization in floating-point arithmetic computes an upper trapezoidal factor $\hat{R}$ that is the exact $R$-factor of a matrix close to $A$, column by column, with respect to an exact orthogonal matrix $\tilde{Q}$; for fixed $m, n$ the relative perturbation is $O(m n u)$ as $u \to 0$.

**Arithmetic.** Let $p \ge 1$ be an integer and $u = 2^{-p}$. The floating-point numbers are the $s \cdot 2^e$ with integers $s$ and $e$ and $|s| < 2^p$; the exponent is unbounded, so nothing overflows or underflows. $\mathrm{fl}(x)$ is the floating-point number nearest to $x$, with ties to even. A floating-point dot product adds the rounded products from left to right, starting at $0$ and rounding after each addition.

**Algorithm.** Let $A \in \mathbb{R}^{m \times n}$ with $m \ge n$, and start with $B = A$. For $k = 1, \dots, n$ let $x$ be the current $k$-th column of $B$.

1. *Norm and target.* Let $\nu = \mathrm{fl}(\sqrt{d})$, where $d$ is the floating-point dot product of $(x_k, \dots, x_m)$ with itself. The target is $\tau = \nu$ if $x_k < 0$ and $\tau = -\nu$ otherwise, so the signs of $\tau$ and $x_k$ are opposite when $x_k$ is nonzero; at $x_k = 0$ the target is $-\nu$.
2. *Normal.* Let $y$ be $0$ above position $k$, $y_k = \mathrm{fl}(x_k - \tau)$ and $y_i = x_i$ for $i > k$. Let $t = \mathrm{fl}(\sqrt{d'})$ with $d'$ the floating-point dot product of $y$ with itself. The computed normal is $v_k = 0$ if $t = 0$, and otherwise its entries are $\mathrm{fl}(y_i / t)$.
3. *Trailing update.* Only the entries $B_{ij}$ with $i \ge k$ and $j \ge k$ change. With $s_j$ the floating-point dot product of $v_k$ and the $j$-th column of $B$ and $c_j = \mathrm{fl}(2 s_j)$, the new entry is $\mathrm{fl}\bigl(B_{ij} - \mathrm{fl}(c_j\, (v_k)_i)\bigr)$.

After the last step the entries of $B$ below the diagonal are set to $0$; the result is $\hat{R}$. The orthogonal factor $\hat{Q} \in \mathbb{R}^{m \times m}$ is accumulated by applying the same rounded update, now to all rows and columns, to $I_m$ with the normals in reverse order $v_n, \dots, v_1$.

**Statement.** There is a universal integer constant $c \ge 1$ such that the following holds whenever $c m n u < 1$. Write $\tilde{\gamma}_{mn} = \gamma_{c m n} = c m n u / (1 - c m n u)$. There exist an exact orthogonal matrix $\tilde{Q} \in O(m)$ and a perturbation $\Delta A \in \mathbb{R}^{m \times n}$ such that

$$
A + \Delta A = \tilde{Q} \hat{R}, \qquad \|\Delta a_j\|_2 \le \tilde{\gamma}_{mn} \|a_j\|_2 \quad (1 \le j \le n), \qquad \|\Delta A\|_F \le \tilde{\gamma}_{mn} \|A\|_F,
$$

where $a_j, \Delta a_j$ denote the $j$-th columns of $A, \Delta A$. Moreover

$$
\|\hat{Q} - \tilde{Q}\|_F \le \sqrt{m}\, \tilde{\gamma}_{mn}, \qquad \|\hat{Q}^T \hat{Q} - I_m\|_F \le 2 \sqrt{m}\, \tilde{\gamma}_{mn} + m\, \tilde{\gamma}_{mn}^2.
$$

For fixed $m, n$ the last bound is $O(m^{3/2} n u)$ as $u \to 0$, independently of the condition number of $A$. Unlike Gaussian elimination without pivoting, Householder QR needs no growth factor.

## Expansion

Statement prerequisites:

- [The constant $\gamma_n$ of rounding error analysis](../gamma.md)
- [QR factorization by Householder reflections](../../../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/qr-factorization/qr-factorization-by-householder-reflections.md)
- [Is Householder Run](../../../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/is-householder-run.md)

Proof prerequisites:

- [The constant $\gamma_n$ of rounding error analysis](../gamma.md)
- [Is Householder Run](../../../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/is-householder-run.md)

## Sources

- [N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002](https://doi.org/10.1137/1.9780898718027), Chapter 19, Theorem 19.4 and Lemma 19.3, pp. 358–361.
