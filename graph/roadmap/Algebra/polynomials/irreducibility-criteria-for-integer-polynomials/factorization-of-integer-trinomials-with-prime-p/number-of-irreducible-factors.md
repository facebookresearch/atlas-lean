# The prime-power exponent bounds the number of irreducible factors

Let $f(X)=X^n+\epsilon_1 X^m+\epsilon_2 p^k$, where $p$ is prime, $k\ge2$, $n>m\ge1$ are integers, and each sign is $1$ or $-1$. In $\mathbb Q[X]$, write the irreducible factors with leading coefficient one. Then

$$f=g_1\cdots g_r,\qquad 1\le r\le k,$$

where the $g_i$ are pairwise distinct and nonreciprocal. In particular no factor recurs: $r$ counts the factors of the polynomial itself, not only of its square-free part. For a factor $g$ of degree $d$, the reciprocal polynomial is obtained by reversing its coefficients, $X^d g(1/X)$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)
- [Reciprocal polynomial](../../reciprocal-0-1-polynomials/is-reciprocal-poly.md), for reversal of a polynomial’s coefficients.

## Proof depends on

- [Simple roots outside the unit circle for prime-power trinomials](simple-roots-outside-the-unit-circle.md), for simplicity of the roots and the strict lower bound on their moduli.
- [Prime elements in a commutative monoid with zero](../../../divisibility-and-gcd/prime-elements.md), for prime divisibility in the product of the constant coefficients.

The proof of Theorem 1.3 chooses monic integer factors. The absolute value of each constant coefficient is the product of the moduli of its roots, so it exceeds one. These positive integers multiply to $p^k$, and each therefore uses at least one of the $k$ copies of $p$.

## Expansion

Formalize the factor count and nonreciprocity from Koley–Reddy, Theorem 1.3 (p. 116, proof on p. 118).

## Related results

- [Cohn's irreducibility criterion](../cohn-criterion.md)

## Sources

- Biswajit Koley and A. Satyanarayana Reddy, [*Irreducibility criterion for certain trinomials*](https://malayajournal.org/articles/MJM0S010028.pdf), *Malaya Journal of Matematik* S, no. 1 (2019), 116–119, DOI 10.26637/MJM0S01/0028, Theorem 1.3, p. 116, and its proof using Theorems 3.2–3.3, p. 118.
