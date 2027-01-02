# Sparse quotient representations for rational roots of monic specializations

Fix positive integers $d,\ell$. Let $F\in\mathbb C[t_1,\ldots,t_\ell,y]$ be nonconstant, monic in $y$ and of degree at most $d$ in each variable separately, including $y$. Take integers $n_1,\ldots,n_\ell\ge0$, not necessarily distinct. An exponent zero means substitution of $1$.

There is a bound $B_6(d,\ell)$ depending only on $d,\ell$ such that every rational function $g\in\mathbb C(x)$ satisfying

$$
F(x^{n_1},\ldots,x^{n_\ell},g(x))=0\quad\text{in }\mathbb C(x)
$$

can be written as $p(x)/q(x)$ for $p,q\in\mathbb C[x]$, $q\ne0$, each with at most $B_6(d,\ell)$ nonzero coefficients. The numerator and denominator need not be coprime. Although monicity makes $g$ a polynomial, this bound counts terms of the two chosen polynomials separately, not of the expanded quotient.

## Depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Multivariate polynomials over a commutative semiring](../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Every element of the fraction field is a quotient of embedded elements](../../rings-and-fields/integral-domains-and-fields-of-fractions/quotients-of-embedded-domain-elements.md)
- [Evaluation of a regular function at a point](../polynomial-maps-between-affine-spaces/aeval.md)
- [Descending a sparse quotient through a power substitution](sparse-quotients-under-power-substitution.md), for descent after an auxiliary power substitution.

## Proof depends on

- [Composition of regular functions](../polynomial-maps-between-affine-spaces/comp.md)
- A rational function integral over $\mathbb C[x]$ lies in $\mathbb C[x]$.
- The reduction in §4 uses factorization, resolution of singularities and the alternative in Lemma 4.2: a bounded integer relation among exponents or an invertible matrix of orders of vanishing. The invertible case uses a change of variables and the regular case of Proposition 4.3.
- [Laurent polynomials](../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md), for the variable elimination in Lemma 2.9. Clearing negative powers can destroy monicity.
- Note 2.7 and the deduction on p. 10 allow a larger degree bound at the same smaller number of variables. The leading coefficient used for normalization must remain nonzero after specialization.

## Expansion

Separate the reduction to positive exponents and an irreducible factor from the regularity argument. In the bounded-relation case, choose the eliminated variable so its relation coefficient $h$ is positive, and clear Laurent denominators by a monomial in the remaining variables. For the resulting equation $H(y)=0$ of degree $e$ in $y$, track the leading coefficient $A$: here it is the clearing monomial, so its specialization $A_*$ is nonzero. Use the monic polynomial $A^{e-1}H(Y/A)$ with specialized root $A_*g(x^h)$. Apply the induction hypothesis at the enlarged degree bound, divide by $A_*$ and descend through the power substitution.

In the regular case isolate the series estimates and the induction in §§5–8. Track the dependence on $d,\ell$ through changes of variables and keep the two term counts separate.

## Sources

- Clemens Fuchs, Vincenzo Mantova and Umberto Zannier, [*On fewnomials, integral points and a toric version of Bertini's theorem*](https://arxiv.org/pdf/1412.4548v3), arXiv:1412.4548v3 (10 January 2017), §2.1, warning on p. 8; §2.2, Proposition 2.5, (2.4) and the following note, and Note 2.7, p. 9; deduction of Theorem 2.2 from Proposition 2.5, p. 10; §2.3, Lemmas 2.8 and 2.9, p. 11; Definition 4.1, Lemma 4.2, Proposition 4.3 and the deduction of Proposition 2.5, pp. 13–15; proof of Proposition 4.3, §8, p. 20. The [arXiv listing](https://arxiv.org/abs/1412.4548v3) gives the journal reference, *J. Amer. Math. Soc.* **31** (2018), 107–134.
