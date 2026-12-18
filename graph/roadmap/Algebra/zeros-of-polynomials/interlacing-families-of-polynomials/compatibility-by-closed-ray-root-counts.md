# Compatibility by closed-ray root counts

**Lemma (Savage–Visontai, proof of Lemma 2.5, citing Chudnovsky–Seymour, 3.5).** Let $p,q\in\mathbb R[x]$ be nonzero real-rooted polynomials with positive leading coefficients. For $h=p$ or $h=q$ and $t\in\mathbb R$, let $N_h(t)$ be the number of roots of $h$ in $[t,\infty)$, counted with multiplicity. Call $p$ and $q$ compatible if $up+vq$ has only real roots for every pair of nonnegative real weights $u,v$ that are not both zero. Then $p$ and $q$ are compatible if and only if

$$
|N_p(t)-N_q(t)|\le 1 \qquad\text{for every }t\in\mathbb R.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), over $\mathbb R$, for the weighted sum and the leading coefficients.
- [Real-rooted polynomials](../real-rooted-polynomials/is-real-rooted.md), for the input polynomials and their weighted sums.

## Sources

- Carla D. Savage and Mirkó Visontai, [*The $s$-Eulerian polynomials have only real roots*](https://doi.org/10.1090/S0002-9947-2014-06256-9), *Transactions of the American Mathematical Society* **367** (2015), no. 2, 1441–1466. [arXiv:1208.3831v3](https://arxiv.org/pdf/1208.3831v3), §2.2, p. 4, defines compatibility; the proof of Lemma 2.5, p. 6, gives the closed-ray criterion and cites Chudnovsky–Seymour, 3.5.
