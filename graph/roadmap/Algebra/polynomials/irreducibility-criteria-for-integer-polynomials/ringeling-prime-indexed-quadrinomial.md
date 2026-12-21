# Ringeling’s irreducible prime-indexed quadrinomial

Let $p$ be a prime number with $p\equiv 3\pmod 4$. Then the polynomial

$$F_p(X)=X^p+pX^{(p+1)/2}-X+p$$

is irreducible in $\mathbb Q[X]$: it cannot be written as a product of two rational-coefficient polynomials of positive degree.

## Depends on

- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible elements in a monoid](../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [A power of the variable plus lower-degree terms is monic](../univariate-polynomial-arithmetic/monic-polynomials-of-fixed-degree/monic-sum-of-a-power-and-lower-terms.md)
- [Gauss's lemma: a factorization over the field of fractions gives one over the ring](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/gauss-lemma-factorization.md)
- [Reciprocal polynomial](../reciprocal-0-1-polynomials/is-reciprocal-poly.md), for the reversal $X^d h(1/X)$ of an integer polynomial of degree $d$.
- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md), for the convolution formula for the coefficients of a product.

## Expansion

- Monic integer factors of positive degree
- Ringeling’s Lemma 3.1
- Reversal of a product of nonzero integer polynomials
- Coefficient comparison for the reciprocal products

## Related results

- [Gauss's lemma: a factorization over the field of fractions gives one over the ring](https://github.com/facebookresearch/atlas-lean/blob/538731db6bf8b2036d7a0d04495bd46a65577e66/graph/roadmap/RingTheory/factorization-domains/factorization-in-polynomial-rings/gauss-lemma-factorization.md)
- [Reversal of a product with nonvanishing leading product](https://github.com/facebookresearch/atlas-lean/blob/c7fa5a11d4c34625bbbbfd0a03c5458f5d6c2782/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/reversal-and-reciprocal-polynomials/reversal-of-a-product.md)
- [An irreducibility test using common complex roots with the mirror](https://github.com/facebookresearch/atlas-lean/blob/af5d156aa1cf126de7ea74a835d8e329040c4051/graph/roadmap/Algebra/polynomials/irreducibility-criteria-for-integer-polynomials/irreducibility-of-unit-trinomials/common-complex-roots.md) concerns unit trinomials, a different family.

## Sources

- Berend Ringeling, [*On Lehmer’s question for integer-valued polynomials*](https://doi.org/10.5802/jtnb.1287), *Journal de Théorie des Nombres de Bordeaux* **36** (2024), no. 2, 527–536. Theorem 1.3, p. 528; §3, pp. 529–532, proves irreducibility for the monic polynomial $f_p^*=p f_p$ displayed on p. 530.
