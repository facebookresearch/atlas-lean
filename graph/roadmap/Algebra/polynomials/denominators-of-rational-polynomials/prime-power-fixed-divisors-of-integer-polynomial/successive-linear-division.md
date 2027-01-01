# Divisibility of the coefficients from successive linear divisions

Let $p$ be prime, $n\geq1$ an integer and $0\ne f\in Q_{n,0}$ have degree $d$. Here $Q_{n,0}$ consists of the polynomials in $\mathbb Z[X]$ whose values on all multiples of $p$ are divisible by $p^n$. For each integer $k\geq0$ put

$$G_k(X)=\prod_{h=0}^{k-1}(X-hp),\qquad G_0(X)=1.$$

Start with $u_0=f$. For $0\leq k<d$, divide $u_k$ by $X-kp$ in $\mathbb Z[X]$ to write

$$u_k=(X-kp)u_{k+1}+c_k,\qquad c_k=u_k(kp).$$

Put $c_d=u_d$, identifying the final constant polynomial with its integer value. These integer coefficients give

$$f=\sum_{k=0}^d c_kG_k.$$

Write $v_p(m)$ for the exponent of $p$ in a positive integer $m$. For any $0\leq k\leq d$ with $e(k)=v_p((pk)!)<n$,

$$p^{n-e(k)}\mid c_k.$$

The constant term of this expansion is retained: $c_0=f(0)$.

## Depends on

- [Grouping the evaluation ideals according to their radical](grouped-classes.md)
- [The divisibility of a spaced falling product on multiples of p](spaced-products.md)
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Contracting a prime-power condition to a single residue class](one-residue-class.md)
- [First-order Taylor expansion of a polynomial](../../../zeros-of-polynomials/taylor-expansion-and-double-roots/exists-unique-taylor-remainder.md), for divisibility of $f(X)-f(a)$ by $X-a$ over the integers.
- [The divisibility of a spaced falling product on multiples of p](spaced-products.md), for the common power of $p$ dividing the values of $G_k$ and its exact exponent at $kp$.
- [Remainder at a linear divisor](../../univariate-polynomial-arithmetic/linear-divisor-remainder.md), for the evaluation formula for $c_k$.
- [Uniqueness of quotient and remainder for a monic divisor](../../univariate-polynomial-arithmetic/monic-division-uniqueness.md), for the successive quotients.

## Sources

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/pdf/1304.7450v3), arXiv:1304.7450v3 (7 May 2014), §3, (5)–(6), p. 12, Lemma 3.3 and its proof, pp. 13–14, especially the remainder recurrence (7). Published in *Journal of Algebra* 398 (2014), 227–242.
