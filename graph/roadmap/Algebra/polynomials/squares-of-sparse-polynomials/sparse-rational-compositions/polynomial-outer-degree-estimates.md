# Outer degrees for polynomial and Laurent polynomial composites

Let $k$ be algebraically closed of characteristic zero. Let $A\in k[t]$ and $h\in k[x,x^{-1}]$ be nonconstant. Exclude $h=ax^n+b+cx^{-n}$ for all $a,b,c\in k$ and integers $n\ge1$, allowing zero coefficients. Let $r\ge1$ be the number of nonzero coefficients of $A(h)$ at exponents **other than zero**.

- If $h\in k[x]$, then $\deg A\le 2r(r-1)$.
- If $A(h)\notin k[x]$, then $\deg A\le 2(2r-1)(r-1)$.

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

Separate the polynomial estimate from the Laurent estimate. For the latter, distinguish a polynomial in $x^{-1}$ from a composite with poles at both zero and infinity. Record the term estimates for each pole pattern with the constant coefficient omitted.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/content/serial-article-files/31810), *J. Eur. Math. Soc.* **14** (2012), no. 1, 175–208, notation, p. 176, Theorems 1.1 and 1.2, p. 178 (outer-degree conclusions), and the application in §5.1, p. 198.
