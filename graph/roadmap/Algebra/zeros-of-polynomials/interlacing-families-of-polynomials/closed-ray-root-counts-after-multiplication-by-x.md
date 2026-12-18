# Closed-ray root counts after multiplication by x

**Lemma (Savage–Visontai, proof of Lemma 2.5).** Let $f\in\mathbb R[x]$ be nonzero and real-rooted with nonnegative coefficients. For $h=f$ or $h=xf$ and $t\in\mathbb R$, let $N_h(t)$ be the number of roots of $h$ in $[t,\infty)$, counted with multiplicity. Then

$$
N_{xf}(t)=N_f(t)+\begin{cases}1,&t\le 0,\\0,&t>0.\end{cases}
$$

The factor $x$ contributes one copy of the root $0$, which belongs to the ray even at $t=0$.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), over $\mathbb R$, for multiplication by the indeterminate.
- [Real-rooted polynomials](../real-rooted-polynomials/is-real-rooted.md), for roots counted with multiplicity.

## Sources

- Carla D. Savage and Mirkó Visontai, [*The $s$-Eulerian polynomials have only real roots*](https://doi.org/10.1090/S0002-9947-2014-06256-9), *Transactions of the American Mathematical Society* **367** (2015), no. 2, 1441–1466. [arXiv:1208.3831v3](https://arxiv.org/pdf/1208.3831v3), proof of Lemma 2.5, p. 6, gives the root-count identity for $xf$ on the closed ray.
