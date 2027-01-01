# Degree bounds under the non-Laurent condition

Let $k$ be an algebraically closed field of characteristic zero. Let $\ell\ge1$ be an integer and let $f=P/Q$ with $P,Q\in k[x]$, $Q\ne0$ and at most $\ell$ nonzero coefficients altogether, counting constants and counting the two polynomials separately before cancellation. Suppose $f(x)=g(h(x))$ with $g,h\in k(x)$ nonconstant. The degree of a nonconstant $u\in k(x)$ is $[k(x):k(u)]$, the larger of its numerator and denominator degrees after cancellation.

Assume $h$ satisfies NL, meaning that no linear fractional transformation over $k$ applied to $h$ gives a Laurent polynomial. For **every** factorization $h=p\circ q$ with $p,q\in k(x)$ nonconstant, assume that either $q$ satisfies NL or

$$
q(x)=\lambda(ax^n+bx^{-n})
$$

for some $a,b\in k$, positive integer $n$ and linear fractional transformation $\lambda$ over $k$. Either coefficient may be zero. Here a linear fractional transformation is $\lambda(t)=(At+B)/(Ct+D)$ with $A,B,C,D\in k$ and $AD-BC\ne0$.

Then, without assuming $P,Q$ coprime,

$$
\deg f\le 267\cdot 5^{\ell}(\deg h-1),\qquad
\deg g\le 267\cdot 5^{\ell}.
$$

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Polynomial fractions with regular denominators](../../../../FieldTheory/transcendental-extensions/rational-functions-over-a-commutative-ring/total-fractions.md)
- [Term count of a chosen rational presentation](terms-in-a-rational-presentation.md)
- [The non-Laurent condition for a rational function](non-laurent-condition.md)
- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md)
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [The extension degree given by a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)

## Proof depends on

- [Nonconstant rational functions are transcendental over the constants](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/nonconstant-transcendental.md)
- [Extending a domain embedding by taking quotients](../../../rings-and-fields/integral-domains-and-fields-of-fractions/extension-to-fractions.md)
- [Tower law for degrees of field extensions](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Coefficients after a power substitution](coefficients-after-power-substitution.md)
- [Contracting a product with a polynomial in a power of the variable](contraction-of-a-product.md)
- [The normalized numerator and denominator are coprime](../../../../FieldTheory/transcendental-extensions/evaluating-rational-functions-at-a-point/coprime-representatives.md)
- [A polynomial relation for the indeterminate over a rational subfield](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/polynomial-relation.md)
- [The reduced relation polynomial over the generated field is irreducible](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/irreducible-relation.md)
- [Separability of irreducibles in characteristic zero](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/irreducibles-in-characteristic-zero.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Testing conjugacy by evaluating one minimal polynomial](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/conjugate-elements-and-their-minimal-polynomials/integral-root-test.md)
- [Viète’s formulas for a product of linear factors](../../multivariate-polynomials-and-their-coefficients/symmetric-polynomials/vieta.md)
- [Root multiplicity under a regular scaling factor](../../univariate-polynomial-arithmetic/scaling-the-roots-of-a-polynomial/multiplicity.md)
- [One monic multiple of minimum weight for each support](../../../zeros-of-polynomials/taylor-expansion-and-double-roots/sparse-multiples-with-prescribed-support/minimum-weight.md)

## Expansion

One missing prerequisite is invariance of the attainable pairs of numerator and denominator term counts under power substitution: for $F\in k(x)$ and a positive integer $d$, the pairs for $F(x^d)$ and $F(x)$ are the same, counting before cancellation.

Other prerequisites: the normalization for cases (H1) and (H2) of §3, the exponent-gap bounds and the term-count recurrence for a pole or a zero at the origin (§§4.1–4.2), all with the hypothesis on every right factor.

The multiplicity and function-field unit estimates are Lemmas 2.1–2.2, pp. 181–182. For the local expansions and conjugate estimates see Lemma 2.4, pp. 183–184, and Lemmas 3.1–3.2, pp. 187–192.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/journals/jems/articles/4246), *Journal of the European Mathematical Society* **14** (2012), no. 1, 175–208, [DOI 10.4171/JEMS/299](https://doi.org/10.4171/JEMS/299), [published text](https://ems.press/content/serial-article-files/31810), notation, pp. 176–177, Definition NL and Theorem 1.5, p. 179, and §4, pp. 192–198.
