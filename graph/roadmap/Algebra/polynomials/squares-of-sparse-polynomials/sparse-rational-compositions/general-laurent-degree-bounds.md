# Degree bounds for a Laurent inner function without coprimality

Let $k$ be algebraically closed of characteristic zero and let $\ell\ge1$ be an integer. Choose $P,Q\in k[x]$ with $Q\ne0$ and at most $\ell$ nonzero coefficients altogether. Count constants and count the two polynomials separately **before cancellation**. Common factors are allowed.

Suppose $f=P/Q=g(h(x))$, where $g\in k(t)$ and $h\in k[x,x^{-1}]$ are both nonconstant. No such presentation exists for $\ell=1$. Assume $h\ne ax^n+b+cx^{-n}$ for every $a,b,c\in k$ and every integer $n\ge1$. The coefficients in this exclusion may vanish.

For a nonconstant rational function $u$ of a variable $z$, its degree is $[k(z):k(u)]$, equivalently the larger of the numerator and denominator degrees **after cancellation**. Then

$$
\deg f\le 2016\cdot 5^{\ell}(\deg h-1),\qquad
\deg g\le 2016\cdot 5^{\ell}.
$$

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Term count of a chosen rational presentation](terms-in-a-rational-presentation.md)
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [Degree of a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)

## Proof depends on

- [Transcendence of nonconstant rational functions](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/nonconstant-transcendental.md)
- [Tower law for extension degrees](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Linear fractional substitutions](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md), for inversion of the input and translation of the inner function.
- [Descent of a presentation through a power substitution](power-substitution-and-term-count.md)
- [Right factors after power descent](laurent-right-factor-alternatives.md)
- [Degree estimate with a pole at zero](laurent-pole-bound.md)
- [Degree estimate with a zero at zero](laurent-zero-bound.md)

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/content/serial-article-files/31810), *J. Eur. Math. Soc.* **14** (2012), no. 1, 175–208, notation, pp. 176–177, Theorem 1.4(ii), p. 179, §3, pp. 184–187 and 192, and §§5.2–5.3, pp. 199–204.
