# A lower bound for an integer polynomial evaluated away from its roots

Let $g\in\mathbb Z[X]$ have degree $d\ge1$ and leading coefficient $b$. Write $z_1,\ldots,z_d$ for its complex roots, counted with multiplicity. Let $m,q\in\mathbb Z$ with $q\ne0$. If $|m-z_i|>|q|$ for every $1\le i\le d$, then

$$
|g(m)|=|b|\prod_{i=1}^{d}|m-z_i|>|q|.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md) for complex absolute value.

## Proof depends on

- [Nonconstant complex polynomials have a root](../../../zeros-of-polynomials/real-rooted-polynomials/roots-ne-zero-of-nat-degree-pos.md)
- [The factor theorem for a linear polynomial](../../univariate-polynomial-arithmetic/factor-theorem.md) for successive extraction of linear factors over $\mathbb C$, including repeated roots.
- Evaluation of a product of linear factors with the leading coefficient retained, and multiplicativity of the complex modulus.
- The absolute value of a nonzero integer is at least one, and a nonempty finite product of real numbers greater than $|q|\ge1$ is greater than $|q|$.

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/75F0D5BFE575274DC80E5FD5A2109424/S0008439500014739a.pdf/irreducibility_of_polynomials_that_have_one_large_coefficient_and_take_a_prime_value.pdf), *Canadian Mathematical Bulletin* **52** (2009), no. 4, 511–520, [doi:10.4153/CMB-2009-052-9](https://doi.org/10.4153/CMB-2009-052-9), [proof of Lemma 1.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/75F0D5BFE575274DC80E5FD5A2109424/S0008439500014739a.pdf/irreducibility_of_polynomials_that_have_one_large_coefficient_and_take_a_prime_value.pdf#page=5), p. 515 (PDF page 5), equation (1) for the leading coefficient and product over the roots of the factor, then the strict bound in the last sentence before the proof of Theorem 1.2.
- A. I. Bonciocat, N. C. Bonciocat and A. Zaharescu, [*On the irreducibility of polynomials that take a prime power value*](https://ssmr.ro/bulletin/pdf/54-1/Bonciocat.pdf), *Bull. Math. Soc. Sci. Math. Roumanie* **54** (102) (2011), no. 1, 41–54, §2, proof of Lemma 2.1, p. 45 (PDF page 5), equation (1) and the strict inequality at the end of the proof. The product estimate uses only the degree, the absolute leading coefficient and the distances to the roots, not the prime-power condition.
- Mathlib: [Polynomial.Splits.eval_eq_prod_roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L311 "Polynomial.Splits.eval_eq_prod_roots") for the product formula and [Int.one_le_abs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Unbundled/Int.lean#L80 "Int.one_le_abs") for the lower bound on nonzero integers.
