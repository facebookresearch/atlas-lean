# Contracting a prime-power condition to a single residue class

Let $p$ be prime, $n\geq1$, and let $a\in\mathbb Z$ represent $\alpha\in\mathbb Z_p$ modulo $p^n$. In $\mathbb Z[X]$,

$$N_\alpha^{\,n}\cap\mathbb Z[X]=(p^n,X-a).$$

An integer polynomial belongs to the ideal on the right if and only if $p^n\mid f(a)$. It is primary with radical $(p,X-j)$ for $j\equiv a\pmod p$. Two such contractions agree precisely when their evaluation points agree modulo $p^n$, not merely modulo $p$.

## Depends on

- [Value conditions at individual p-adic integers](adic-value-ideals.md)
- [Integer polynomials with all values divisible by a prime power](prime-power-value-ideal.md)
- [Congruence modulo an element of an additive commutative monoid](../../../../GroupTheory/group-basics/congruence-modulo.md)
- [Lasker–Noether theorem: primary decomposition in a Noetherian module](../../../../RingTheory/noetherian-and-artinian-rings/lasker-noether-theorem.md)
- [Radical of an ideal](../../../../RingTheory/commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideal.md)

## Proof depends on

- [Value conditions at individual p-adic integers](adic-value-ideals.md)
- [Approximations as sums of p-adic digits](../../../../NumberTheory/p-adic-numbers/p-adic-expansions/appr-eq-sum-padic-digit.md)
- [First-order Taylor expansion of a polynomial](../../../zeros-of-polynomials/taylor-expansion-and-double-roots/exists-unique-taylor-remainder.md), for divisibility of $f(X)-f(a)$ by $X-a$ over the integers.
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/quotient-ring.md)
- [Lasker–Noether theorem: primary decomposition in a Noetherian module](../../../../RingTheory/noetherian-and-artinian-rings/lasker-noether-theorem.md)

## Expansion

Divide by the monic linear polynomial to identify the remainder with $f(a)$. Compare evaluation at $a$ and at $\alpha$ modulo $p^n$; use contraction of a primary ideal and the level-one maximal ideal for the radical. Test $X-a$ to distinguish the residue classes.

## Sources

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/pdf/1304.7450v3), arXiv:1304.7450v3 (7 May 2014), §2, Lemma 2.1, pp. 6–7; §3, Lemma 3.1 and Remark 1, (3), p. 9. Published in *Journal of Algebra* 398 (2014), 227–242.
