# An annulus without roots gives an irreducibility test

Let $f\in\mathbb Z[X]$ have positive degree. Choose an integer $m$, a positive prime $p$ and a nonzero integer $q$ such that $f(m)=pq$. Suppose there are positive real numbers $A,B$ with

$$A<|m|-|q|<|m|+|q|<B.$$

If $f$ has no complex root $z$ with $A<|z|<B$, then $f$ is irreducible in $\mathbb Q[X]$. The annulus is open: the root-exclusion hypothesis does not forbid roots on its boundary circles.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md) for the radii of the two boundary circles.

## Proof depends on

- [Undergraduate ring theory: a reading guide](../../../../RingTheory/commutative-rings/undergraduate-ring-theory-reading-guide.md), §8, for Gauss’s lemma applied to the primitive part. The nonzero content can be absorbed into one of the two positive-degree factors.
- [A small factor value when the product is a prime multiple](a-factor-value-dividing-the-cofactor.md)
- [Root distances on either side of a gap in moduli](distance-on-either-side-of-the-gap.md)
- [A lower bound for an integer polynomial evaluated away from its roots](evaluation-away-from-all-roots.md)
- A root of either factor is a root of the product after extending the coefficients to $\mathbb C$.

## Related results

- [Cohn's irreducibility criterion](../cohn-criterion.md)
- [An irreducibility test using common complex roots with the mirror](https://github.com/facebookresearch/atlas-lean/blob/af5d156aa1cf126de7ea74a835d8e329040c4051/graph/roadmap/Algebra/polynomials/irreducibility-criteria-for-integer-polynomials/irreducibility-of-unit-trinomials/common-complex-roots.md)

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/75F0D5BFE575274DC80E5FD5A2109424/S0008439500014739a.pdf/irreducibility_of_polynomials_that_have_one_large_coefficient_and_take_a_prime_value.pdf), *Canadian Mathematical Bulletin* **52** (2009), no. 4, 511–520, [doi:10.4153/CMB-2009-052-9](https://doi.org/10.4153/CMB-2009-052-9), Lemma 1.1, p. 512, and its proof, p. 515, with positive degree made explicit here.
- Mathlib: [Polynomial.eq_C_content_mul_primPart](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Content.lean#L228 "Polynomial.eq_C_content_mul_primPart") for extracting the content and [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussLemma.lean#L317 "Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast") for Gauss’s lemma over the integers.
