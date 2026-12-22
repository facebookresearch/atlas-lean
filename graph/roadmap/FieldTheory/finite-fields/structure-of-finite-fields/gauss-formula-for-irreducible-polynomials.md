# Gauss's formula for the number of monic irreducible polynomials over $\mathbb{F}_q$

Let $\mathbb{F}_q$ be a finite field with $q$ elements, let $n \ge 1$ be an integer and let $\mu$ be the [Möbius function](../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md). Then the number of monic irreducible polynomials of degree $n$ in $\mathbb{F}_q[X]$ is

$$
\frac{1}{n} \sum_{d \mid n} \mu\!\left(\frac{n}{d}\right) q^{d},
$$

where $d$ runs over the positive divisors of $n$, $1$ and $n$ included.

## Remarks

Chebolu and Mináč attribute the formula to Gauss in the case where $q$ is prime; Gauss's text was not consulted here. The count over $\mathbb{Z}/p\mathbb{Z}$ in a prime degree is also stated on its own: [Monic irreducible polynomials of prime degree over Z/pZ](../polynomials-over-finite-fields/fingerprinting-with-irreducible-polynomials/ncard-monic-irreducible-mul-of-prime.md).

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Möbius function](../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

- [The Galois field with pⁿ elements](../finite-field-existence.md)
- [Alg equiv of card eq](../nonempty-alg-equiv-of-card-eq.md)
- [An irreducible of degree $d$ over $\mathbb{F}_q$ divides $X^{q^n} - X$ exactly when $d$ divides $n$](irreducible-divides-x-pow-q-pow-n-sub-x-iff.md)
- [Over a finite field there is a monic irreducible polynomial of every degree](irreducible-polynomials-of-every-degree.md)
- [The subfields of $\mathbb{F}_{p^n}$ correspond to the divisors of $n$](subfields-correspond-to-divisors.md)

## Sources

- Sunil K. Chebolu and Ján Mináč, *Counting irreducible polynomials over finite fields using the inclusion-exclusion principle*, arXiv:1001.0409v6, https://arxiv.org/abs/1001.0409v6, p. 1 (the displayed formula and the convention on $\mu$), with the proof on pp. 2–3. The arXiv listing states the paper was accepted to Mathematics Magazine (arXiv:1001.0409v6, listing read 10 December 2026).
