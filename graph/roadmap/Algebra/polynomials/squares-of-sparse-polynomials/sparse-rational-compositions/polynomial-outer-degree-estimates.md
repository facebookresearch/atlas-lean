# Outer degree for a polynomial inner function

Let $k$ be algebraically closed of characteristic zero and let $A\in k[t]$ and
$h\in k[x]$ be nonconstant. Suppose $h$ is not of the form $ax^n+b$ with
$a,b\in k$ and $n\ge1$ an integer. Write $r\ge1$ for the number of **positive**
exponents with nonzero coefficient in $A(h(x))$. Then

$$
\deg A\le 2r(r-1).
$$

The constant coefficient does not count. For a polynomial inner function the
exclusion above is the Laurent exclusion $ax^n+b+cx^{-n}$ with $c=0$.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Polynomials in one variable](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree from the largest exponent](../../univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md)
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

- [Transcendence of nonconstant rational functions](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/nonconstant-transcendental.md)
- [Degree of a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)
- [Tower law for extension degrees](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)

## Expansion

Check the polynomial estimate in Theorem 1.1 with this term convention.
Distinguish the degree of the composite from the degree of $A$ when using
the tower $k(A(h))\subseteq k(h)\subseteq k(x)$.

## Related results

- [A degree bound from the number of nonconstant terms in a composite polynomial](../degree-bounds-for-sparse-polynomial-compositions/degree-bound.md) gives the stronger estimate $\deg(A(h))+r-1\le2r(r-1)\deg h$.

## Sources

- Clemens Fuchs and Umberto Zannier, *Composite rational functions expressible with few terms*, J. Eur. Math. Soc. 14 (2012), no. 1, 175–208, notation, p. 176, Theorem 1.1, p. 178 (polynomial case), and the application in §5.1, p. 198, DOI 10.4171/JEMS/299.
