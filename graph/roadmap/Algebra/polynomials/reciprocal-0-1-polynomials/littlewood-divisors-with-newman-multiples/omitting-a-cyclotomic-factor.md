# Omitting a cyclotomic factor in the Newman multiple test

Let $P\in\mathbb Z[X]$ and let $m>1$ be an integer. Write $\Phi_m$ for the $m$-th cyclotomic polynomial over $\mathbb Z$. Then

$$
\Phi_m P\text{ has a Newman multiple}\quad\Longleftrightarrow\quad P\text{ has a Newman multiple}.
$$

A Newman multiple is a multiple in $\mathbb Z[X]$ with coefficients in $\{0,1\}$ and constant term $1$. The index $m=1$ is excluded.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Cyclotomic polynomials by change of coefficients](cyclotomic-polynomial-by-change-of-coefficients.md)
- [Having a Newman multiple](having-a-newman-multiple.md)

## Proof depends on

- [Newman polynomials](newman-polynomial.md)

## Expansion

Separate the two divisibility directions. In the direction adding $\Phi_m$, account for the constant term and the coefficient restriction of the new witness, including when $P$ already has a factor $\Phi_m$.

## Sources

- P. Drungilas, J. Jankauskas, G. Junevičius, L. Klebonas and J. Šiurys, [*On certain multiples of Littlewood and Newman polynomials*](https://www.koreascience.or.kr/article/JAKO201831446783346.pdf), *Bulletin of the Korean Mathematical Society* **55** (2018), no. 5, 1491–1501, §6, p. 1500, the equivalence for indices greater than one.
- P. Drungilas, J. Jankauskas, G. Junevičius, L. Klebonas and J. Šiurys, [*On certain multiples of Littlewood and Newman polynomials*](https://arxiv.org/pdf/1801.07179v2), arXiv:1801.07179v2 (2018), §6, p. 10, omission of cyclotomic factors in the Newman search.
