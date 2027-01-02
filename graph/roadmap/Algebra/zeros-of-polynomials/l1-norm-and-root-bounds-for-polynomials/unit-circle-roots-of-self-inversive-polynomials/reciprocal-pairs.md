# The symmetry across the unit circle

Let $P(z)=\sum_{k=0}^n a_kz^k$ be self-inversive over $\mathbb C$, of degree $n\ge1$. The paired coefficients satisfy $|a_{n-k}|=|a_k|$ for $0\le k\le n$. In particular $a_0\ne0$. The roots off the unit circle are paired by $z\mapsto1/\overline z$: the numbers of roots in $|z|<1$ and in $|z|>1$, counted with multiplicity, are equal.

## Depends on

- [Self-inversive polynomials](self-inversive.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)
- [Root multiplicity of a polynomial](../../subspace-polynomials-over-finite-fields/root-multiplicity.md)

## Proof depends on

- [Self-inversive polynomials](self-inversive.md)
- [An injective coefficient map preserves root multiplicity](../../subspace-polynomials-over-finite-fields/multiplicity-under-embedding.md), for complex conjugation of the coefficients.
- [Reversal preserves polynomial products](../../../polynomials/irreducibility-criteria-for-integer-polynomials/factorization-of-integer-trinomials-with-prime-p/reversal-preserves-polynomial-products.md)
- [Root multiplicity in a product](../../taylor-expansion-and-double-roots/repeated-roots-of-new-polynomial-pell-factors/multiplicities-and-distinct-roots/product-multiplicity.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../card-roots-le-degree.md), for finiteness of the set of roots.

## Sources

- R. S. Vieira, [*On the number of roots of self-inversive polynomials on the complex unit circle*](https://arxiv.org/pdf/1504.00615v2), Ramanujan J. 42 (2017), 363–369; arXiv:1504.00615v2, (1.2)–(1.4), p. 1, and the inside/outside comparison following (1.16), p. 3.
- Mathlib, [`Polynomial.eval₂_reverse_mul_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L330), for the values of a reversed polynomial.
