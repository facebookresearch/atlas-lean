# The Dickson matrix has the determinant of the linearized map

**Lemma (Wu–Liu, Proposition 4.3, determinant assertion).** Let $q$ be a prime power, let $n\ge 1$, and put $E=\mathbb F_{q^n}$. For the $\mathbb F_q$-linear map $L(x)=\sum_{i=0}^{n-1}a_i x^{q^i}$ on $E$, with $a_i\in E$, let $D_L$ have $(i,j)$ entry $a_{(j-i)\bmod n}^{q^i}$ for $0\le i,j<n$. Then

$$\det_E D_L=\det_{\mathbb F_q}L,$$

where the scalar on the right is viewed in $E$ through the inclusion $\mathbb F_q\subseteq E$.

## Proof

The matrix of $L$ in an $\mathbb F_q$-basis computes $\det_{\mathbb F_q}L$. Viewing that matrix over $E$ sends its determinant to the same scalar in $E$. It is similar to $D_L$ over $E$, so the two matrices have the same determinant.

## Depends on

- [The Dickson matrix is similar to the matrix in a field basis](dickson-basis-similarity.md), for the comparison over $E$.
- [Determinant of a linear map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md), for the determinant over $\mathbb F_q$.

## Sources

- Baofeng Wu and Zhuojun Liu, [*Linearized polynomials over finite fields revisited*](https://doi.org/10.1016/j.ffa.2013.03.003), *Finite Fields and Their Applications* **22** (2013), 79–100. [arXiv:1211.5475v1](https://arxiv.org/pdf/1211.5475v1), §4, Proposition 4.3, pp. 11–12.
