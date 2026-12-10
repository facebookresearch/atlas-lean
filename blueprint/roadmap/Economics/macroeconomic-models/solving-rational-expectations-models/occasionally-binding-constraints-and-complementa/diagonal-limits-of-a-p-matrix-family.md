# Diagonal limits of a P-matrix family

In this page, following the source's Definition 8, a square matrix is a *P-matrix* (*P₀-matrix*) if all of its principal minors, the determinants of
the submatrices obtained by deleting the same rows and columns, are positive (nonnegative).

In the setting of the [upper bound on the existence constant](upper-bound-on-the-existence-constant.md), with the spectral radius of $G$ below $1$ and $M_{t,k}$ the
entries of the news matrix for all $t, k \ge 1$, let $d_j = \lim_{\tau\to\infty}M_{\tau,\tau+j}$ be the diagonal limits of its part 1, for $j \in \mathbb Z$.

**Proposition 4** (second part). If for every finite $T$ the matrix $M_{1:T,1:T}$ is a P-matrix, then for every $S \ge 1$ the $S \times S$ Toeplitz matrix $D^{(S)}$ with
entries $D^{(S)}_{i,j} = d_{j-i}$ is a P₀-matrix.

*Proof.* Fix $S$ and, for $\tau \ge 0$, let $N^{(\tau)}$ be the $S \times S$ matrix with entries $N^{(\tau)}_{i,j} = M_{\tau+i,\tau+j}$. It is the principal submatrix of $M_{1:T,1:T}$, $T = \tau + S$,
on the indices $\tau + 1, \dots, \tau + S$, so each principal submatrix of $N^{(\tau)}$ is a principal submatrix of $M_{1:T,1:T}$, and every principal minor of $N^{(\tau)}$ is positive.
As $\tau \to \infty$, for each $i, j$,

$$N^{(\tau)}_{i,j} = M_{\tau+i,(\tau+i)+(j-i)} \to d_{j-i} = D^{(S)}_{i,j} .$$

A determinant is a polynomial in the entries, so each principal minor of
$D^{(S)}$ is the limit of the corresponding principal minors of $N^{(\tau)}$, hence nonnegative. $\square$

The source states this result in its online Appendix C.1 and proves it by the continuity of determinants, with the diagonal limits from its
Appendix H.4; here the spectral radius of $G$ below $1$ is the hypothesis of the linked page. The first part of the source's Proposition 4, on the
computability of the limits, is not stated here.

## Depends on

- [Upper bound on the existence constant](upper-bound-on-the-existence-constant.md)

## Proof depends on

None.

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author-hosted online appendix accompanying the author's accepted manuscript, Definition 8 (appendix p.8), and Appendix C.1, Proposition 4 and the paragraph after it (appendix p.11).
