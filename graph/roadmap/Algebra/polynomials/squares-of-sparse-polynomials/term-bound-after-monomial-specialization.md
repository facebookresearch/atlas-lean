# A term bound for polynomial roots after monomial specialization

Fix positive integers $d,\ell$. Let $F\in\mathbb C[t_1,\ldots,t_\ell,y]$ be nonconstant, monic in $y$ and of degree at most $d$ in each variable separately, including $y$. Take integers $n_1,\ldots,n_\ell\ge0$, not necessarily distinct. An exponent zero means substitution of $1$.

There is a bound $B_1(d,\ell)$ depending only on $d,\ell$ such that every $g\in\mathbb C[x]$ satisfying the polynomial identity

$$
F(x^{n_1},\ldots,x^{n_\ell},g(x))=0
$$

has at most $B_1(d,\ell)$ nonzero coefficients. This counts terms of $g$ itself, including its constant term if nonzero. It does not count terms of a chosen fraction representing $g$.

## Depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Multivariate polynomials over a commutative semiring](../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Evaluation of a regular function at a point](../polynomial-maps-between-affine-spaces/aeval.md)
- [Sparse quotient representations for rational roots of monic specializations](sparse-quotients-for-rational-roots.md), for a bounded numerator and denominator before recovering the polynomial.

## Proof depends on

- [Composition of regular functions](../polynomial-maps-between-affine-spaces/comp.md)
- [Laurent polynomials](../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- In the cleared equation (8.1), equal exponents give integer linear equations, and cancellation within each group gives equations on the coefficients. The proof uses a bounded basis for the resulting lattice of exponents.
- A Laurent polynomial ring over $\mathbb C$ is integrally closed. The monic equation bounds the exponents in the Laurent polynomial representing the quotient. Monomial substitution may identify terms.

## Expansion

Separate the finitely many patterns of equal exponents from the passage to a Laurent polynomial identity. Keep the denominator nonzero in the fraction field, and obtain a uniform bound on the Laurent support before specializing back to one variable.

## Sources

- Clemens Fuchs, Vincenzo Mantova and Umberto Zannier, [*On fewnomials, integral points and a toric version of Bertini's theorem*](https://arxiv.org/pdf/1412.4548v3), arXiv:1412.4548v3 (10 January 2017), §1.1, Theorem 1.2 and (1.1), p. 2; §2.2, Proposition 2.5, p. 9; the treatment of zero exponents on p. 14; §8, proof of Theorem 1.2, (8.1), conditions (I)–(II) and the integrality argument, pp. 21–22. The [arXiv listing](https://arxiv.org/abs/1412.4548v3) gives the journal reference, *J. Amer. Math. Soc.* **31** (2018), 107–134.
