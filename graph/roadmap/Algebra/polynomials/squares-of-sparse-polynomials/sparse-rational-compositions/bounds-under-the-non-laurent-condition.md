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
- [Term count of a chosen rational presentation](terms-in-a-rational-presentation.md)
- [The non-Laurent condition for a rational function](non-laurent-condition.md)
- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md)
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [The extension degree given by a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)

## Proof depends on

- [Nonconstant rational functions are transcendental over the constants](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/nonconstant-transcendental.md)
- [Tower law for degrees of field extensions](../../../../LinearAlgebra/bases-and-dimension/tower-law.md), for the degree of a composition.
- The multiplicity and function-field unit estimates are Lemmas 2.1–2.2, pp. 181–182. For the local expansions and conjugate estimates see Lemma 2.4, pp. 183–184, and Lemmas 3.1–3.2, pp. 187–192.

## Expansion

Carry out the normalizations and the reduction to the two cases (H1) and (H2) of §3. Separate the pole and zero at the origin as in §§4.1–4.2. Formalize the gap in the exponents, the estimates for a conjugate and the induction on the number of terms, retaining the hypothesis on every right factor.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/journals/jems/articles/4246), *Journal of the European Mathematical Society* **14** (2012), no. 1, 175–208, [DOI 10.4171/JEMS/299](https://doi.org/10.4171/JEMS/299), [published text](https://ems.press/content/serial-article-files/31810), notation, pp. 176–177, Definition NL and Theorem 1.5, p. 179, and §4, pp. 192–198.
