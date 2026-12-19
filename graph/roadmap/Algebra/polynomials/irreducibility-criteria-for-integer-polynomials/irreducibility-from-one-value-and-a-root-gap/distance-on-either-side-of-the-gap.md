# Root distances on either side of a gap in moduli

Let $m,q\in\mathbb Z$ with $q\ne0$, and let $z\in\mathbb C$. Either of the following conditions suffices for $|m-z|>|q|$:

- $|z|<|m|-|q|$;
- $|z|>|m|+|q|$.

The second condition does not require $|m|>|q|$.

## Depends on

- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md) for the usual modulus on $\mathbb C$.

## Proof depends on

- The reverse triangle inequality for the absolute value of a difference.

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/75F0D5BFE575274DC80E5FD5A2109424/S0008439500014739a.pdf/irreducibility_of_polynomials_that_have_one_large_coefficient_and_take_a_prime_value.pdf), *Canadian Mathematical Bulletin* **52** (2009), no. 4, 511–520, [doi:10.4153/CMB-2009-052-9](https://doi.org/10.4153/CMB-2009-052-9), [proof of Lemma 1.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/75F0D5BFE575274DC80E5FD5A2109424/S0008439500014739a.pdf/irreducibility_of_polynomials_that_have_one_large_coefficient_and_take_a_prime_value.pdf#page=5), p. 515 (PDF page 5), after (1), the two inequalities for the distance to a root. The [proofs of Propositions 1.4 and 1.5](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/75F0D5BFE575274DC80E5FD5A2109424/S0008439500014739a.pdf/irreducibility_of_polynomials_that_have_one_large_coefficient_and_take_a_prime_value.pdf#page=6), p. 516, use the outer and inner bounds separately, in that order.
- A. I. Bonciocat, N. C. Bonciocat and A. Zaharescu, [*On the irreducibility of polynomials that take a prime power value*](https://ssmr.ro/bulletin/pdf/54-1/Bonciocat.pdf), *Bull. Math. Soc. Sci. Math. Roumanie* **54** (102) (2011), no. 1, 41–54, §2, proof of Lemma 2.1, p. 45 (PDF page 5), the two reverse triangle inequalities following (1). See also the outer estimate in the proof of Theorem 1.2, p. 47, and the inner estimate in the proof of Proposition 1.10, p. 51. These distance comparisons do not use the prime-power condition.
- Mathlib: [abs_norm_sub_norm_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Basic.lean#L880 "abs_norm_sub_norm_le") for the reverse triangle inequality.
