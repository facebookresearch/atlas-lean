# Descending modular divisibility by a monic polynomial

Let $D\subseteq D'$ be domains with fraction fields $K\subseteq K'$ and assume $D'\cap K=D$ inside $K'$. If $p\in D[X]$ is monic and $d\in D$, then

$$\big(dD'[X]+pD'[X]\big)\cap D[X]=dD[X]+pD[X].$$

In particular a polynomial in $D[X]$ that is divisible by $p$ modulo $d$ after extension to $D'$ already has this property over $D$. When $d=0$, monicity suffices for $(p)D'[X]\cap D[X]=(p)D[X]$, without the intersection hypothesis on the fields and domains.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../rings-and-fields/domain.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [Injectivity of the induced map on quotient rings](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-rings-and-their-universal-property/injectivity-of-the-induced-map-on-quotient-rings.md)
- [Uniqueness of quotient and remainder for a monic divisor](../../univariate-polynomial-arithmetic/monic-division-uniqueness.md)

## Expansion

- Contraction of the principal ideal $dD'$ to $dD$ under the intersection hypothesis, and for $d=0$ without that hypothesis.
- The criterion for membership in $dD[X]+pD[X]$ in terms of divisibility in $(D/dD)[X]$.

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §3, Lemma 3.1 and Remark 3.1, p. 563; proof on p. 564.
