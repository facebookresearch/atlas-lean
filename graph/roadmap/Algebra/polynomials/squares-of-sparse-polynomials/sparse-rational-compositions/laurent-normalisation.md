# Laurent normalisation of a right factor

Let $k$ be an algebraically closed field of characteristic zero. Let
$g,p,q\in k(x)$ be nonconstant and write $f=g\circ h$ with $h=p\circ q$,
where composition means substitution. The right factor $q$ may be $h$
itself, with $p(x)=x$. For nonconstant $z\in k(x)$ put
$\deg z=[k(x):k(z)]$.

Suppose $q$ satisfies neither of the following conditions:

- **NL:** no linear fractional transformation over $k$ takes $q$ to a Laurent polynomial.
- **Exceptional form:** $q(x)=\lambda(ax^n+bx^{-n})$ for some $a,b\in k$, positive integer $n$ and linear fractional transformation $\lambda$ over $k$. Either coefficient may vanish.

Here a linear fractional transformation is $t\mapsto (At+B)/(Ct+D)$ with
$A,B,C,D\in k$ and $AD-BC\ne 0$.

The reduction attributed to Fuchs and Zannier (not read; unverified) gives
a linear fractional transformation $\mu$ over $k$ and a nonconstant
$G\in k(x)$ such that $r=\mu\circ q$ is a nonconstant Laurent polynomial and

$$
f=G\circ r,\qquad \deg G\ge \deg g,\qquad
r(x)\ne ux^m+v+wx^{-m}
$$

for every positive integer $m$ and all $u,v,w\in k$, including zero.
The identity uses the same $f$ regardless of whether its chosen numerator
and denominator are coprime.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Substitution of a transcendental element in a rational function](rational-substitution.md)
- [The extension degree given by a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)
- [The non-Laurent condition for a rational function](non-laurent-condition.md)
- [Exceptional inner functions in the outer degree bound](exceptional-inner-function.md), here for nonconstant $q$.
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md), in one variable.
- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md), for the linear fractional change of value.

## Proof depends on

- [Nonconstant rational functions are transcendental over the constants](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/nonconstant-transcendental.md)
- [Tower law for degrees of field extensions](../../../../LinearAlgebra/bases-and-dimension/tower-law.md), for degree multiplication and invariance under a linear fractional change.

## Sources

- [Clemens Fuchs and Umberto Zannier, *Composite rational functions expressible with few terms*, Journal of the European Mathematical Society **14** (2012), no. 1 (Theorems 1.4–1.5 and Definition NL, p. 179; deduction of the Main Theorem, p. 180)][fuchs2012composite] (not read; unverified).

[fuchs2012composite]: https://ems.press/journals/jems/articles/4246
