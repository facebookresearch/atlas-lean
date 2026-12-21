# Differential elimination by dimension counting

Let $K$ be a field of characteristic zero and $x_1,\ldots,x_m$ indeterminates, $m\ge 1$. Let $D_i$ act as formal partial differentiation in $x_i$ on coefficients: $D_i a=aD_i+\partial_{x_i}a$. The $D_i$ commute with one another. Let $f$ belong to a left module over the differential operator ring $K(x_1,\ldots,x_m)\langle D_1,\ldots,D_m\rangle$.

The span of the mixed derivatives of $f$, including $f$ itself, over $K(x_1,\ldots,x_m)$ is finite-dimensional if and only if the following holds. For every choice of $m+1$ symbols from

$$
\{x_1,\ldots,x_m,D_1,\ldots,D_m\},
$$

there is a nonzero polynomial differential operator using only those symbols and scalars from $K$ that sends $f$ to zero. Here an operator is written as a finite sum of monomials with the variables to the left of the derivatives; nonzero refers to its coefficients, not to its action on the module.

## Depends on

- [Multivariable Ore algebra](../ore-algebras-and-symbolic-integration/multivariable-ore-algebra.md), with the differential operators
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Multivariate polynomials](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Sources

- S. Chen, M. Kauers and C. Koutschan, [*Creative Telescoping*](https://arxiv.org/pdf/2505.05345v1), Institut Henri Poincaré lecture notes, arXiv:2505.05345v1, §1.11, Definition 40 and Theorem 41 including the dimension bounds in its proof, pp. 53–54.
