# Remainders modulo spaced products preserve divisibility on a residue class

Let $p$ be prime and let $n,j$ be integers with $n\geq 1$ and $0\leq j<p$. Write $Q_{n,j}$ for the ideal of polynomials $f\in\mathbb Z[X]$ satisfying $p^n\mid f(j+pt)$ for every $t\in\mathbb Z$.

Let $k\geq 1$ be an integer with $v_p((pk)!)\geq n$, where $v_p$ denotes the exponent of $p$ in a positive integer. For $f\in Q_{n,j}$, write its division by the monic polynomial $G_k(X-j)$ as

$$f(X)=q(X)G_k(X-j)+r(X),\qquad G_k(X-j)=\prod_{h=0}^{k-1}(X-j-hp),$$

where $q,r\in\mathbb Z[X]$ and either $r=0$ or $\deg r<k$. Then $r\in Q_{n,j}$.

## Depends on

- [Grouping the evaluation ideals according to their radical](grouped-classes.md)
- [The divisibility of a spaced falling product on multiples of p](spaced-products.md)
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)
- [Uniqueness of quotient and remainder for a monic divisor](../../univariate-polynomial-arithmetic/monic-division-uniqueness.md)

## Proof depends on

- [The divisibility of a spaced falling product on multiples of p](spaced-products.md)
- [Contracting a prime-power condition to a single residue class](one-residue-class.md), for the evaluation test.

## Sources

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/pdf/1304.7450v3), *Journal of Algebra* 398 (2014), 227–242; arXiv:1304.7450v3, §3, Remark 2, (4), p. 10, for $Q_{n,j}$, and Definition 3.1, p. 13, for $G_k$. The remainder statement is derived here.
