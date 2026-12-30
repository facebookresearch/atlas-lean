# Constructing a tame automorphism with two prime coordinate degrees

Let $3\le p_1<p_2$ be primes, let $a,b$ be nonnegative integers and suppose
$d=ap_1+bp_2\ge p_2$. Put $U=x+z^{p_1}$ and $V=y+z^{p_2}$. Then

$$
(x,y,z)\longmapsto (U,V,z+U^aV^b)
$$

is a tame polynomial automorphism of $\mathbb C^3$ with ordered coordinate total degrees
$(p_1,p_2,d)$. Either exponent may be zero. In particular $a=0$, $b=1$ gives $d=p_2$.

Here tame means a finite composition of invertible complex linear maps and triangular maps
$(x,y,z)\mapsto(x,y+f(x),z+g(x,y))$ with $f\in\mathbb C[x]$ and $g\in\mathbb C[x,y]$.

## Depends on

- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md)
- [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md)
- [Total degree of a multivariate polynomial](../../multivariate-polynomials-and-their-coefficients/total-degree-by-exponent-sums.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)

## Proof depends on

- [Homogeneous weights add under multiplication](../../multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weight-of-a-product.md), with unit weights for the leading terms of $U^aV^b$.

## Sources

The displayed construction is derived here. The realization result is credited to
[Karaś](README.md#sources), Proposition 3 (p. 2) (not read; unverified).
