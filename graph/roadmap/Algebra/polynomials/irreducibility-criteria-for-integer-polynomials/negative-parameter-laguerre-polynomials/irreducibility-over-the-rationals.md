# Irreducibility of the negative-parameter Laguerre family over the rationals

Let $n\ge 1$ and $23\le r\le60$ be integers. With the sign convention of Jindal–Laishram–Sarma, write the monic integer polynomial as

$$ P_{n,r}(x)=n!L_n^{(-1-n-r)}(x)=\sum_{j=0}^n\frac{n!}{j!}\binom{n-j+r}{n-j}x^j. $$

Then $P_{n,r}$ is irreducible in $\mathbb Q[x]$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), with the displayed coefficients viewed in $\mathbb Q$.
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md), applied to $\mathbb Q[x]$.

## Proof depends on

- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md), for the prime valuations of coefficients.
- [Legendre's formula with integer summands](../../../../NumberTheory/distribution-of-primes/prime-gaps-short-intervals/breusch-s-theorem-on-primes-between-x-and-9x-8/part-07/legendre-sum9.md), for valuations of factorial ratios.
- In arXiv v1, Definition 3 (p. 3) uses coefficient valuations in reverse exponent order. Lemmas 2.2 and 2.5–2.9 and Corollary 3.2 provide the factor-degree restrictions and finite reduction used in §4.

## Expansion

Follow the exclusions of possible rational factor degrees in §4 of arXiv v1 (pp. 9–13), including the residual cases there.

## Related results

- [Reducible degrees for diagonal Laguerre polynomials](https://github.com/facebookresearch/atlas-lean/blob/8d8b2c17782d63f33867d5887e1bff1b8445fa0d/graph/roadmap/Algebra/orthogonal-polynomials/diagonal-laguerre-polynomials/reducible-degrees.md) treats the different choice of parameter $+n$.

## Sources

- Ankita Jindal, Shanta Laishram and Ritumoni Sarma, [*Irreducibility and Galois groups of generalized Laguerre polynomials $L_n^{(-1-n-r)}(x)$*](https://doi.org/10.1016/j.jnt.2017.08.003), *Journal of Number Theory* **183** (2018), 388–406. Locators in the authors’ [arXiv:1901.01071v1](https://arxiv.org/pdf/1901.01071v1): normalizations on pp. 1–2; Theorem 1.1(i) on p. 2.
