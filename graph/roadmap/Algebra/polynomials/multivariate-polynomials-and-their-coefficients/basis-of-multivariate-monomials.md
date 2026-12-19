# The monomial basis of a multivariate polynomial algebra

Let $I$ be any set and $R$ a commutative semiring with identity. The **monomial basis** of the $R$-module $R[X_i\mid i\in I]$ is indexed by all finitely supported functions $a:I\to\mathbb N$. Its vector at $a$ is the monomial $\prod_{i\in I} X_i^{a(i)}$ with coefficient one. The coordinate of a polynomial at $a$ is its coefficient at that exponent vector.

## Sources

- Mathlib: [MvPolynomial.basisMonomials](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Basic.lean#L198 "MvPolynomial.basisMonomials") for the basis and coordinate map, and [MvPolynomial.coe_basisMonomials](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Basic.lean#L202 "MvPolynomial.coe_basisMonomials") for the basis elements.
