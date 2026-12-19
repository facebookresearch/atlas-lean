# Irreducibility when the middle term is linear

For a positive prime $p$, integers $n\ge2$ and $k\ge2$, and signs $\epsilon_1,\epsilon_2\in\{-1,1\}$, the polynomial

$$X^n+\epsilon_1 X+\epsilon_2 p^k$$

is irreducible in $\mathbb Q[X]$. The choices of sign are independent, and the middle term has exponent one.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Simple roots outside the unit circle for prime-power trinomials](simple-roots-outside-the-unit-circle.md), for the root bound applied to monic integer factors.
- [Reciprocal polynomial](../../reciprocal-0-1-polynomials/is-reciprocal-poly.md), for the reversal used on one of the two putative factors.

For $n=2$ the journal proof uses the rational root test and the fact that consecutive integers are coprime. For $n\ge3$ a nontrivial monic factorization over $\mathbb Q$ would give two monic integer factors with constant terms divisible by $p$. Reversing just one factor preserves the product with the reversal of the full polynomial. Equations (3.2)–(3.3) then give incompatible coefficients in degree $2n-1$.

## Expansion

Formalize the linear-middle-term criterion of Koley–Reddy, Theorem 1.2 (p. 116), including the coefficient comparison on p. 119.

## Related results

- [The prime-power exponent bounds the number of irreducible factors](factor-count-for-prime-power-trinomials.md)
- [Irreducibility of the Selmer family over the rationals](https://github.com/facebookresearch/atlas-lean/blob/af5d156aa1cf126de7ea74a835d8e329040c4051/graph/roadmap/Algebra/polynomials/irreducibility-criteria-for-integer-polynomials/irreducibility-of-unit-trinomials/selmer-over-the-rationals.md)

## Sources

- Biswajit Koley and A. Satyanarayana Reddy, [*Irreducibility criterion for certain trinomials*](https://malayajournal.org/articles/MJM0S010028.pdf), *Malaya Journal of Matematik* S, no. 1 (2019), 116–119, DOI 10.26637/MJM0S01/0028, Theorem 1.2, p. 116, and its proof, p. 119.
