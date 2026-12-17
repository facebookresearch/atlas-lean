# Divisibility of the coefficients from successive linear divisions

Let $p$ be prime, $n\geq1$ and $0\ne f\in Q_{n,0}$ have degree $d$. Start with $u_0=f$. For $0\leq k<d$, divide $u_k$ by $X-kp$ to write $u_k=(X-kp)u_{k+1}+c_k$, with $c_k=u_k(kp)$; put $c_d=u_d$. These integer coefficients give $f=\sum_{k=0}^d c_kG_k$. For any $0\leq k\leq d$ with $e(k)=v_p((pk)!)<n$,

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
- [The divisibility of a spaced falling product on multiples of p](spaced-products.md)

## Expansion

Track the remainder after each monic division, beginning with $f(0)$. Evaluate the identity at $kp$. The earlier terms vanish modulo $p^n$ on this class, and $G_k(kp)=p^k k!$ gives the required power in the next coefficient.

## Sources

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/pdf/1304.7450v3), arXiv:1304.7450v3 (7 May 2014), §3, (5)–(6), p. 12, Lemma 3.3 and its proof, pp. 13–14, especially the remainder recurrence (7). Published in *Journal of Algebra* 398 (2014), 227–242.
