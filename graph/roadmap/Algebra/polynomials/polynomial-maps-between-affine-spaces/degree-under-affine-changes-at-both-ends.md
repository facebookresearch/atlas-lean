# The maximum coordinate degree is invariant under affine changes at both ends

Let $K$ be a field, $n,m\ge 1$, and $F=(F_1,\ldots,F_m)$ a formal
polynomial map from $K^n$ to $K^m$. Put

$$
D(F)=\max_{1\le j\le m}\deg_{\mathrm{tot}} F_j,
$$

with total degree zero for the zero polynomial. Let $A$ on $K^m$ and
$B$ on $K^n$ be invertible affine maps, each given by an invertible
linear map followed by translation. Then

$$
D(A\circ F\circ B)=D(F).
$$

Thus a monomial of total degree at least two with nonzero coefficient
in any coordinate of $A\circ F\circ B$ rules out the possibility that
every coordinate of $F$ has total degree at most one.
The individual coordinate degrees need not be preserved. The assertion
concerns polynomial substitution, not equality of values on $K$-points.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Regular functions](regular-function.md)
- [Composition of regular functions](comp.md)
- [Total degree of a multivariate polynomial](../multivariate-polynomials-and-their-coefficients/total-degree-by-exponent-sums.md)
- [The coordinate-space automorphism of an invertible matrix](../../../LinearAlgebra/matrix-algebra/invertible-matrices/invertible-matrices-as-linear-equivalences/the-coordinate-space-automorphism-of-an-invertib.md), for $x\mapsto Ux$ and its inverse.

## Proof depends on

- [Multivariate polynomials over a commutative semiring](../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), for addition of exponent vectors when multiplying monomials.
- The total degree of a sum of two polynomials is at most the larger of their total degrees.
- The total degree of a product of two polynomials is at most the sum of their total degrees.
- The inverse of $x\mapsto Ux+v$ for invertible $U$ is $y\mapsto U^{-1}(y-v)$.
- [Associativity of composition of regular functions](comp-assoc.md)
- [The identity is a left unit for composition](id-comp.md)
- [The identity is a right unit for composition](comp-id.md)

## Expansion

The proof is derived here and given in the accompanying commit message.
State the total-degree bounds for sums and products on separate pages.

## Sources

The degree comparison is derived here by expanding the affine substitutions.
