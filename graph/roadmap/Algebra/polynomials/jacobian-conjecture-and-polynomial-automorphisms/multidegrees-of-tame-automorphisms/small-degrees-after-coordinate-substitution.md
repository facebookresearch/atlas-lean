# Small degrees after substitution of two coordinates

Let $f,g$ be two distinct coordinates of a polynomial automorphism of $\mathbb C^3$.
Suppose their total degrees $m=\deg f$ and $n=\deg g$ satisfy $1<m<n$ and
$\gcd(m,n)=1$. For a nonzero polynomial $H(X,Y)=\sum_{i,j}c_{ij}X^iY^j$ over $\mathbb C$,
write

$$
W=\max_{c_{ij}\ne 0}(mi+nj).
$$

If $\deg H(f,g)<mn-m-n+2$, then $\deg H(f,g)=W$. In particular every degree below this
threshold attained by such a substitution is a nonnegative integer combination of $m$ and $n$.

## Depends on

- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md)
- [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for polynomial substitution and the inverse identities.
- [Total degree of a multivariate polynomial](../../multivariate-polynomials-and-their-coefficients/total-degree-by-exponent-sums.md)
- [Homogeneity for a choice of variable weights](../../multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md), with weights $m,n$.

## Proof depends on

- [Projection onto a single weighted component](../../multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/component-projection.md), for the terms of weight $W$.
- [Two representations by coprime generators](../../../../NumberTheory/numerical-semigroups/primes-in-numerical-semigroups-with-two-generato/two-generator-dvd-sub-of-eq.md), for the spacing of the exponents of $Y$.
- [Root multiplicity after formal differentiation](../../../zeros-of-polynomials/taylor-expansion-and-double-roots/root-multiplicity-after-formal-differentiation.md), over the field of rational functions.
- [Jacobian matrix of a regular function](../../polynomial-maps-between-affine-spaces/jacobian.md)
- [Chain rule for polynomial substitution](../../../not-yet-classified/pderiv-aeval/pderiv-aeval.md)
- [Degree drop under a nonzero partial derivative](../../../not-yet-classified/pderiv-aeval/total-degree-pderiv-lt.md)

## Sources

This threshold for coprime degrees is derived here using formal derivatives and a Jacobian minor.
