# Degree bounds for a Laurent inner function

Let $k$ be an algebraically closed field of characteristic zero. Let $\ell\ge1$ be an integer and let $f=P/Q$ with $P,Q\in k[x]$, $Q\ne0$ and at most $\ell$ nonzero coefficients altogether, counting constants and counting the two polynomials separately before cancellation. Suppose $f(x)=g(h(x))$ with $g,h\in k(x)$ nonconstant. The degree of a nonconstant $u\in k(x)$ is $[k(x):k(u)]$, the larger of its numerator and denominator degrees after cancellation.

Assume $h\in k[x,x^{-1}]$ and that $h(x)\ne ax^n+b+cx^{-n}$ for all $a,b,c\in k$ and positive integers $n$. The coefficients in this exclusion may vanish.

If $P$ and $Q$ are coprime, then

$$
\deg f\le 2(2\ell-1)(\ell-1)\deg h,\qquad
\deg g\le 2(2\ell-1)(\ell-1).
$$

With no coprimality assumption, one has

$$
\deg f\le 2016\cdot 5^{\ell}(\deg h-1),\qquad
\deg g\le 2016\cdot 5^{\ell}.
$$

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Term count of a chosen rational presentation](terms-in-a-rational-presentation.md)
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [The extension degree given by a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)
- [The normalized numerator and denominator are coprime](../../../../FieldTheory/transcendental-extensions/evaluating-rational-functions-at-a-point/coprime-representatives.md), for the coprimality convention, imposed only in the first case.

## Proof depends on

- [Nonconstant rational functions are transcendental over the constants](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/nonconstant-transcendental.md)
- [Tower law for degrees of field extensions](../../../../LinearAlgebra/bases-and-dimension/tower-law.md), for the degree of a composition.
- The reduced case uses the Laurent polynomial estimate cited in §5.1, p. 198. For the general case, the auxiliary estimates and permutation group result are in §2, Lemmas 2.1–2.4, pp. 181–184, and the conjugate estimates in §3, Lemmas 3.1–3.2, pp. 187–192.

## Expansion

Separate the reduced case in §5.1, including the Laurent unit factors, from the induction on term count in §§5.2–5.3. For the latter record the reductions of §3 and the choice of a conjugate for the pole at zero, including the use of Lemma 2.3. Treat the zero at zero via §4.2. Keep the count of the original presentation throughout.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/journals/jems/articles/4246), *Journal of the European Mathematical Society* **14** (2012), no. 1, 175–208, [DOI 10.4171/JEMS/299](https://doi.org/10.4171/JEMS/299), [published text](https://ems.press/content/serial-article-files/31810), notation, pp. 176–177, Theorem 1.4(i)–(ii), p. 179, and §5, pp. 198–204.
