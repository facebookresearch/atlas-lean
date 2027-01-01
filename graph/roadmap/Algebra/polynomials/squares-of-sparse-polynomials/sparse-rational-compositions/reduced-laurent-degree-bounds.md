# Degree bounds for a reduced quotient with Laurent inner function

Let $k$ be algebraically closed of characteristic zero, and let $\ell\ge1$ be an integer. Suppose $P,Q\in k[x]$ are **coprime**, $Q\ne0$, and the numbers of nonzero coefficients of $P$ and $Q$ sum to at most $\ell$. Count a constant term in each polynomial in which it occurs.

Let $f=P/Q=g(h(x))$, where $g\in k(t)$ and $h\in k[x,x^{-1}]$ are both nonconstant. No such presentation exists for $\ell=1$. Assume $h\ne ax^n+b+cx^{-n}$ for all $a,b,c\in k$ and integers $n\ge1$, even when some coefficients vanish. For a nonconstant rational function $u$ of a variable $z$, write $\deg u=[k(z):k(u)]$, the larger of the numerator and denominator degrees in lowest terms. Then

$$
\deg f\le 2(2\ell-1)(\ell-1)\deg h,\qquad
\deg g\le 2(2\ell-1)(\ell-1).
$$

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Term count of a chosen rational presentation](terms-in-a-rational-presentation.md)
- [Coprime representatives of a rational function](../../../../FieldTheory/transcendental-extensions/evaluating-rational-functions-at-a-point/coprime-representatives.md)
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [Degree of a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)

## Proof depends on

- [Laurent unit factors in a reduced presentation](laurent-units-in-reduced-presentations.md)
- [Outer degree for a polynomial inner function](polynomial-outer-degree-estimates.md), for each nonconstant numerator or denominator of $g$ when $h\in k[x]$.
- [Outer degree for a nonpolynomial Laurent composite](outer-degree-for-a-nonpolynomial-laurent-composite.md), for each nonconstant numerator or denominator of $g$ when $h$ has a pole at zero.
- [Transcendence of nonconstant rational functions](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/nonconstant-transcendental.md)
- [Tower law for extension degrees](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/content/serial-article-files/31810), *J. Eur. Math. Soc.* **14** (2012), no. 1, 175–208, notation, pp. 176–177, Theorem 1.4(i), p. 179, term count, pp. 184–185, and §5.1, p. 198.
