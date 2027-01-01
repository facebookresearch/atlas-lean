# Outer degree for a nonpolynomial Laurent composite

Let $k$ be algebraically closed of characteristic zero. Let $A\in k[t]$ and
$h\in k[x,x^{-1}]$ be nonconstant and suppose $A(h(x))\notin k[x]$.
Exclude $h=ax^n+b+cx^{-n}$ for all $a,b,c\in k$ and integers $n\ge1$,
including choices with $a=0$ or $c=0$. Let $r\ge1$ count the **nonzero integer
exponents** with nonzero coefficient in $A(h(x))$. Then

$$
\deg A\le 2(2r-1)(r-1).
$$

Count negative and positive exponents, but omit the constant coefficient.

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
- [Outer degree for a polynomial inner function](polynomial-outer-degree-estimates.md): use the variable $x^{-1}$ if $h$ has no positive exponent.
- Two-pole estimate of Fuchs and Zannier, Theorem 1.2, p. 178: for $h$ with both negative and positive exponents under the stated exclusion, the outer degree is at most $2(2r-1)(r-1)$. This case needs a separate proof.

## Expansion

Check the two-pole estimate against the cited theorem. Separate it from the
case $h\in k[x^{-1}]$, where inversion preserves the count and the polynomial
bound is $2r(r-1)$.

## Sources

- C. Fuchs and U. Zannier, *Composite rational functions expressible with few terms*, J. Eur. Math. Soc. 14 (2012), no. 1, 175–208, notation, p. 176, Theorems 1.1 and 1.2, p. 178, and the application in §5.1, p. 198, DOI 10.4171/JEMS/299.
