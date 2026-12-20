# Simple roots outside the unit circle for prime-power trinomials

Let $p$ be a positive prime, let $k\ge2$ and $n>m\ge1$ be integers, and choose $\epsilon_1,\epsilon_2\in\{-1,1\}$ independently. Set

$$f(X)=X^n+\epsilon_1 X^m+\epsilon_2 p^k.$$

This polynomial is separable over $\mathbb Q$. Every complex root $z$ of $f$ is simple and satisfies $|z|>1$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Coprimality test for polynomial separability](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/separability-and-the-formal-derivative.md), for separability as the absence of a repeated root.

## Proof depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md), for the lower bound $p^k\ge4$.

Koley–Reddy use the trinomial discriminant recalled in Theorem 3.1 to exclude a repeated root. The modulus bound is separate: at a root of modulus at most one, the triangle inequality would give $p^k=|z^n+\epsilon_1z^m|\le2$.

## Expansion

Formalize separability and the strict root-modulus bound of Koley–Reddy, Theorems 3.2–3.3 (p. 118).

## Related results

- [Dumas irreducibility criterion](../irreducible-of-dumas-padic-criterion.md)

## Sources

- Biswajit Koley and A. Satyanarayana Reddy, [*Irreducibility criterion for certain trinomials*](https://malayajournal.org/articles/MJM0S010028.pdf), *Malaya Journal of Matematik* S, no. 1 (2019), 116–119, DOI 10.26637/MJM0S01/0028, §3, Theorems 3.2 and 3.3, p. 118, under the hypotheses at the start of that section.
