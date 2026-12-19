# Equal principal minors of a universal Nuij matrix

**Lemma (Kurdyka–Paunescu, §3.1, Lemma 3.3, arXiv v1, p. 7).** Let $d\ge 1$ be an integer, let $a_1,\ldots,a_d$ be real, and let $A$ be a real symmetric $d\times d$ matrix. Suppose that for every list of real numbers $\rho_1,\ldots,\rho_d$, with $p(z)=\prod_{i=1}^d(z-\rho_i)$ and $D=\operatorname{diag}(-\rho_1,\ldots,-\rho_d)$, the following identity holds for all real $z$ and $s$:

$$
\det(zI_d+D+sA)=p(z)+\sum_{k=1}^d a_k s^k p^{(k)}(z).
$$

Here $I_d$ is the identity matrix and $p^{(k)}$ is the $k$th derivative. For any subsets $S,T\subseteq\{1,\ldots,d\}$ of the same positive size, $\det A[S,S]=\det A[T,T]$, where $A[S,S]$ is the submatrix formed by keeping the rows and columns indexed by $S$.

## Proof depends on

- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for comparing coefficients in the root factors.

## Sources

- Krzysztof Kurdyka and Laurentiu Paunescu, *Nuij type pencils of hyperbolic polynomials*, Canadian Mathematical Bulletin **60** (2017), no. 3, 561–570. [arXiv:1504.03665v1](https://arxiv.org/abs/1504.03665v1), §3, p. 6 for the negative-root diagonal convention; §3.1, (3.1) and Lemma 3.3, p. 7.
