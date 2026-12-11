# Ordinary powers suffice when the exponent is at most p

Let $p$ be prime and $1\leq n\leq p$. For each $j=0,\ldots,p-1$ the associated primary component is $Q_{n,j}=(p,X-j)^n$. Over all residues this gives

$$I_{p^n}=I_p^n=\left(p,\prod_{j=0}^{p-1}(X-j)\right)^n.$$

The comparison is between the exponent $n$ and the prime $p$, not between the modulus $p^n$ and $p$.

## Depends on

- [Grouping the evaluation ideals according to their radical](grouped-classes.md)
- [Integer polynomials with all values divisible by a prime power](prime-power-value-ideal.md)
- [Generators of the fixed-divisor ideal at the first power](first-power.md)
- [Ordinary ideal powers always give a lower bound](ordinary-power-containments.md)

## Proof depends on

- [Ordinary ideal powers always give a lower bound](ordinary-power-containments.md)
- [Divisibility of the coefficients from successive linear divisions](successive-linear-division.md)
- [The divisibility of a spaced falling product on multiples of p](spaced-products.md)
- [The primary decomposition of the fixed-divisor ideal](primary-decomposition.md)
- [Generators of the fixed-divisor ideal at the first power](first-power.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../../RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)

## Expansion

Translate the class to zero. Terms of order at least $n$ already belong to the ordinary power. For $k<n\leq p$ the factorial $k!$ contributes no $p$-factor, so the coefficient bounds put every remaining term there as well. Use the product of the components for the global equality.

## Sources

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/pdf/1304.7450v3), arXiv:1304.7450v3 (7 May 2014), §3, Proposition 3.1 and Theorem 3.1, pp. 15–16. Published in *Journal of Algebra* 398 (2014), 227–242.
