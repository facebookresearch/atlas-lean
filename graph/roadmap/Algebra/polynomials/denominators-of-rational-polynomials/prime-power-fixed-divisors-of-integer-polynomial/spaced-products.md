# The divisibility of a spaced falling product on multiples of p

Fix a prime $p$. Put $G_0=1$ and $G_k(X)=\prod_{h=0}^{k-1}(X-hp)$ for $k\geq1$. Define $e(k)=k+v_p(k!)=v_p((pk)!)$. The largest exponent $s$ for which $p^s$ divides every $G_k(pt)$, $t\in\mathbb Z$, is $e(k)$. For $n\geq1$,

$$G_k\in Q_{n,0}\ \Longleftrightarrow\ n\leq e(k),\qquad G_k\in (p,X)^n\ \Longleftrightarrow\ n\leq k.$$

The two tests use different weights once $p$ divides $k!$.

## Depends on

- [Grouping the evaluation ideals according to their radical](grouped-classes.md)
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [Contracting a prime-power condition to a single residue class](one-residue-class.md)
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Scaling a monic linear factor](../../univariate-polynomial-arithmetic/scaling-the-roots-of-a-polynomial/linear-factor.md)
- [Evaluating a scaled polynomial at a scaled argument](../../univariate-polynomial-arithmetic/scaling-the-roots-of-a-polynomial/evaluation.md)
- [Factorial divisibility of a product of consecutive integers](consecutive-integer-product.md)
- [The falling factorial of full length](full-falling-factorial.md), for the evaluation at $t=k$.
- [Multiplicity after multiplication by a power of the base](multiplicity-base-power.md), with base $p$ and $m=k!$.
- [The p-adic valuation of a factorial at a multiple of p](factorial-valuation-at-multiple.md)
- [A product of elements in a product of ideals](product-membership.md), for the factors in $(p,X)$.
- [Powers of an inverse image of an ideal](inverse-image-powers.md), for reduction modulo $p$.
- [Powers of a two-sided principal left ideal](principal-ideal-powers.md), for the ideal $(X)$.
- [Divisibility by a power of the indeterminate](indeterminate-power-divisibility.md)
- [Viète’s formulas for a product of linear factors](../../multivariate-polynomials-and-their-coefficients/symmetric-polynomials/vieta.md), for the coefficient of $X^k$.

## Related results

- [Binomial polynomials form an integral basis in one variable](../../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/witt-vectors/binomial-rings-and-integer-valued-polynomials/binomial-polynomial-basis.md), for the unspaced falling products divided by factorials.

## Sources

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/pdf/1304.7450v3), arXiv:1304.7450v3 (7 May 2014), §3, Definition 3.1, properties (i) and (iii), and the comparisons below them, p. 13. Published in *Journal of Algebra* 398 (2014), 227–242.
