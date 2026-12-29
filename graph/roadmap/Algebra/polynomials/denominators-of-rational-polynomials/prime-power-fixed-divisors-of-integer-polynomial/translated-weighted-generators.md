# Translated weighted generators when the exponent exceeds p

Fix a prime $p$ and integers $n>p$ and $0\leq j<p$. In $\mathbb Z[X]$ let $M_j=(p,X-j)$ and let $Q_{n,j}$ be the ideal of polynomials whose values at every integer congruent to $j$ modulo $p$ are divisible by $p^n$. For integers $p\leq k<n$, write

$$G_k(X)=\prod_{h=0}^{k-1}(X-hp),\qquad w_{n,k}=p^{\max\{0,\,n-v_p((pk)!)\}},$$

where $v_p(m)$ is the exponent of $p$ in the prime factorization of a positive integer $m$. Translating the generators over zero by $X\mapsto X-j$ gives

$$Q_{n,j}=M_j^n+\bigl(w_{n,k}G_k(X-j)\mid p\leq k<n\bigr).$$

Here $M_j^n$ is the ordinary ideal power and the second summand is generated as an ideal of $\mathbb Z[X]$. The weights do not change under the substitution.

## Depends on

- [Weighted generators over zero when the exponent exceeds p](weighted-generators-at-zero.md), for the weights $w_{n,k}$.
- [Grouping the evaluation ideals according to their radical](grouped-classes.md)
- [The divisibility of a spaced falling product on multiples of p](spaced-products.md)
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)
- [Substitution of one univariate polynomial into another](../../univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Sum, intersection and product of two ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)

## Proof depends on

- [Weighted generators over zero when the exponent exceeds p](weighted-generators-at-zero.md), for the ideal equality before translation.
- [Substitution of one univariate polynomial into another](../../univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md), for the substitutions $X\mapsto X-j$ and $X\mapsto X+j$ in opposite directions.
- [Contracting a prime-power condition to a single residue class](one-residue-class.md), for matching the evaluation conditions over zero and over $j$.

## Related results

- [Strict containment of the ordinary power over zero when the exponent exceeds p](strict-ordinary-power.md)

## Sources

- G. Peruginelli, *Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*, *Journal of Algebra* 398 (2014), 227–242; version of 7 May 2014, §3, Proposition 3.2 and its proof, p. 16, and the translation of primary components following Proposition 3.3, p. 17 (not read; unverified).
