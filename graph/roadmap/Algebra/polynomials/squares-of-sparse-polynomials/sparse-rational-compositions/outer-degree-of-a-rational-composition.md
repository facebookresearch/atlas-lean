# Outer degree of a sparse rational composition

Let $k$ be algebraically closed of characteristic zero, and let $\ell$ be a positive integer. Suppose $f=P/Q$ in $k(x)$ for $P,Q\in k[x]$ with $Q\ne0$. Count the nonzero coefficients of $P$ and those of $Q$ separately, including nonzero constant coefficients, and suppose their sum is at most $\ell$. This presentation need not be reduced.

Write $f=g\circ h$ with $g,h\in k(x)$, where composition means substitution of $h(x)$ into $g$. The decomposition is called nontrivial when both degrees exceed one. For a nonconstant rational function $u$, its degree is the extension degree $[k(x):k(u)]$, equivalently the larger of the numerator and denominator degrees **after cancellation**. The degree convention does not change which presentation of $f$ is used to count terms.

**Main Theorem (Fuchs–Zannier).** Suppose there are no $a,b\in k$, $n\in\mathbb N$ and $\lambda\in\mathrm{PGL}_2(k)$ such that

$$
h(x)=\lambda\bigl(ax^n+bx^{-n}\bigr).
$$

Then the outer degree satisfies

$$
\deg g\;\le\;2016\cdot 5^{\ell}.
$$

Here $\lambda(t)=(At+B)/(Ct+D)$ for $A,B,C,D\in k$ with $AD-BC\ne0$. The excluded form applies this transformation **after** the Laurent expression; it does not conjugate that expression by $\lambda$. Neither $a$ nor $b$ is required to be nonzero.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Term count of a chosen rational presentation](terms-in-a-rational-presentation.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), for the chosen numerator and denominator.
- [The extension degree given by a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md), for degree after cancellation.
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md), for the exceptional form.
- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md), for the transformations on the left.

## Proof depends on

- [The non-Laurent condition for a rational function](non-laurent-condition.md)
- [Degree bounds for a Laurent inner function without coprimality](general-laurent-degree-bounds.md)
- [Degree bounds under the non-Laurent condition](bounds-under-the-non-laurent-condition.md)
- [Nonconstant rational functions are transcendental over the constants](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/nonconstant-transcendental.md), for substitution into a rational function.
- [Tower law for degrees of field extensions](../../../../LinearAlgebra/bases-and-dimension/tower-law.md), for degree multiplication and invariance under a linear fractional change.

## Expansion

Use the reduction on p. 180 without cancelling the chosen presentation. Apply Theorem 1.5 when both NL conditions hold. Otherwise normalize either $h$ or a right factor failing both alternatives by a linear fractional map. Verify the exclusion in Theorem 1.4 after this change, and compare the new outer degree with the original one. Use the general bound in Theorem 1.4(ii), not the bound requiring coprimality.

## Related results

- [A degree bound from the number of nonconstant terms in a composite polynomial](https://github.com/facebookresearch/atlas-lean/blob/cd7515db4b7edc0dc1c3eae71a6fd888f209a665/graph/roadmap/Algebra/polynomials/squares-of-sparse-polynomials/degree-bounds-for-sparse-polynomial-compositions/degree-bound.md) counts positive exponents of a polynomial, rather than terms in a rational presentation.
- [Term bounds and finite families for sparse polynomial compositions](https://github.com/facebookresearch/atlas-lean/blob/6582c277a088d4e0ae4707af5f2382cbb24837fc/graph/roadmap/Algebra/polynomials/squares-of-sparse-polynomials/finite-families-of-sparse-compositions/parametrizing-decompositions.md) treats the size and parametrization of polynomial decompositions.
- [Sparsity of polynomial roots of monic equations](https://github.com/facebookresearch/atlas-lean/blob/2570cd13e07e469c9b288d93c5813bbd08e0990e/graph/roadmap/Algebra/polynomials/squares-of-sparse-polynomials/sparsity-of-polynomial-roots-of-monic-equations.md) bounds the number of terms of a polynomial root, not the degree of an outer rational map.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://doi.org/10.4171/JEMS/299), *Journal of the European Mathematical Society* **14** (2012), no. 1, 175–208; Zbl 1244.12001. [Published article](https://ems.press/journals/jems/articles/4246): sparsity and notation on pp. 175–177, Main Theorem on p. 177, Theorems 1.1–1.2 and Remark 1.3 on p. 178, Theorems 1.4–1.5 on p. 179 and deduction on p. 180. The direct argument on p. 180 allows the preliminary polynomial and Laurent polynomial cases to be omitted.
