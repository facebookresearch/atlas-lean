# When fixed linear combinations of consecutive orthogonal polynomials are orthogonal

Let $(P_n)_{n\geq0}$ be monic polynomials in $\mathbb R[x]$, with $\deg P_n=n$, orthogonal for a quasi-definite linear functional. Write their three-term recurrence as

$$
P_0=1,\qquad P_1=x-\beta_0,\qquad xP_n=P_{n+1}+\beta_nP_n+\gamma_nP_{n-1}\quad(n\geq1),
$$

with $\gamma_n\ne0$ for all $n\geq1$. A linear functional $u$ on $\mathbb R[x]$ is quasi-definite if each finite moment matrix $(u(x^{i+j}))_{0\le i,j\le m}$ is nonsingular.

Fix $k\ge1$ and real constants $a_1,\ldots,a_k$ with $a_k\ne0$. Let $(Q_n)_{n\geq0}$ be monic, with $\deg Q_n=n$, and suppose that

$$
Q_n=P_n+\sum_{j=1}^k a_j P_{n-j}\qquad(n\geq k+1).
$$

This does not prescribe $Q_k$. Write its coefficients in the $P$ basis as $Q_k=P_k+\sum_{j=1}^k b_jP_{k-j}$, and put $L=\gamma_{k+1}+a_1(\beta_k-\beta_{k+1})$.

The three conditions below, taken together, are necessary and sufficient for some quasi-definite linear functional on $\mathbb R[x]$ to make the family $(Q_n)$ orthogonal.

**Initial recurrences.** For every $1\le j\le k$ there are real $\widetilde\beta_j,\widetilde\gamma_j$ with $\widetilde\gamma_j\ne0$ such that

$$
xQ_j=Q_{j+1}+\widetilde\beta_jQ_j+\widetilde\gamma_j Q_{j-1}.
$$

**Tail.** For each $n\geq k+2$ one has

$$
\begin{aligned}
\gamma_n+a_1(\beta_{n-1}-\beta_n)&=\gamma_{n-k},\\
a_{j-1}(\gamma_{n-k}-\gamma_{n-j+1})&=a_j(\beta_{n-j}-\beta_n)\qquad(2\le j\le k).
\end{aligned}
$$

**Boundary.** One has $L\ne0$ and

$$
\begin{aligned}
a_j\gamma_{k-j+1}+a_{j+1}(\beta_{k-j}-\beta_{k+1})&=b_j L\qquad(1\le j<k),\\
a_k\gamma_1&=b_kL.
\end{aligned}
$$

Under these conditions the recurrence coefficients of $(Q_n)$, in the same convention as for $(P_n)$, satisfy

$$
\widetilde\beta_n=\beta_n,\qquad \widetilde\gamma_n=\gamma_n+a_1(\beta_{n-1}-\beta_n)\qquad(n\geq k+1).
$$

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) and [Formally orthogonal polynomial family](is-formally-orthogonal.md), here for monic real polynomials indexed by degree.
- [Finite Hankel matrix](../../../LinearAlgebra/special-matrices/hankel-matrices/hankel-fin.md) and [Leading principal submatrix](../../../LinearAlgebra/positive-definite-matrices/sylvester-s-criterion/leading-principal-submatrix.md), for the moment matrices in the definition of quasi-definiteness (v1, p. 2) (not read; unverified).
- [Linear map](../../modules/linear-map.md), for the linear functional $u\colon\mathbb R[x]\to\mathbb R$ in the definition of quasi-definiteness.

## Proof depends on

- [Moment determinants for a monic orthogonal family](orthogonal-moment-determinant.md), to identify quasi-definiteness with the nonzero diagonal required for formal orthogonality.
- [Favard's theorem, forward direction](favard-forward.md), for necessity of the three-term recurrence.
- [A single recurrence for fixed linear combinations](fixed-combination-recurrence.md), with $d_j=b_j$ at $n=k+1$ and $d_j=a_j$ for $n\ge k+2$.
- [Favard's theorem](favard-iff.md), for sufficiency. Its diagonal and lower coefficients are denoted here by $\widetilde\beta_n$ and $\widetilde\gamma_n$, respectively.

## Sources

- M. Alfaro, F. Marcellán, A. Peña and M. L. Rezola, [*When do linear combinations of orthogonal polynomials yield new sequences of orthogonal polynomials?*](https://doi.org/10.1016/j.cam.2009.02.060), *Journal of Computational and Applied Mathematics* **233** (2010), no. 6, 1446–1452. Locators for [arXiv:0711.1740v1](https://arxiv.org/pdf/0711.1740v1): quasi-definiteness and (1.1), p. 2; (2.1) and Proposition 2.1(i)–(iii), p. 4; (2.2) and proof, pp. 5–6 (not read; unverified).

The criterion and the recurrence coefficients are derived here using the stated indexing conventions.
