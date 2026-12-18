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

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) supplies the coefficient lists of $P$ and $Q$, with $k$ as the coefficient field.
- [The extension degree given by a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md) identifies the field degree with the maximum of the two polynomial degrees in reduced form.
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md) in one variable allow the opposite exponents $n$ and $-n$ used in the exceptional inner map.

## Proof depends on

- Remark 1.3 uses the poles of a polynomial or Laurent polynomial to normalize its composition factors by inserting a linear fractional map and its inverse between them.
- Theorems 1.1 and 1.2, recalled from Zannier’s earlier work, supply the polynomial and Laurent bounds for the corresponding normalized cases in the deduction on p. 180.
- Theorem 1.4 handles an inner map that becomes Laurent after a linear fractional change, including when the chosen numerator and denominator have a common factor.
- Theorem 1.5 handles the non-Laurent case under its condition on right factors; if that condition fails, the reduction on p. 180 applies Theorem 1.4 to a Laurent right factor of $h$ and an outer map of degree at least $\deg g$.

## Expansion

Formalize the term count for a chosen numerator and denominator independently of reduction, and the bound for a decomposition whose inner map avoids the stated linear fractional images.

## Related results

- [A degree bound from the number of nonconstant terms in a composite polynomial](https://github.com/facebookresearch/atlas-lean/blob/cd7515db4b7edc0dc1c3eae71a6fd888f209a665/graph/roadmap/Algebra/polynomials/squares-of-sparse-polynomials/degree-bounds-for-sparse-polynomial-compositions/degree-bound.md) counts positive exponents of a polynomial, rather than terms in a rational presentation.
- [Term bounds and finite families for sparse polynomial compositions](https://github.com/facebookresearch/atlas-lean/blob/6582c277a088d4e0ae4707af5f2382cbb24837fc/graph/roadmap/Algebra/polynomials/squares-of-sparse-polynomials/finite-families-of-sparse-compositions/parametrizing-decompositions.md) treats the size and parametrization of polynomial decompositions.
- [Sparsity of polynomial roots of monic equations](https://github.com/facebookresearch/atlas-lean/blob/2570cd13e07e469c9b288d93c5813bbd08e0990e/graph/roadmap/Algebra/polynomials/squares-of-sparse-polynomials/sparsity-of-polynomial-roots-of-monic-equations.md) bounds the number of terms of a polynomial root, not the degree of an outer rational map.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://doi.org/10.4171/JEMS/299), *Journal of the European Mathematical Society* **14** (2012), no. 1, 175–208; Zbl 1244.12001. [Published article](https://ems.press/journals/jems/articles/4246): sparsity and notation on pp. 175–177, Main Theorem on p. 177, Theorems 1.1–1.2 and Remark 1.3 on p. 178, Theorems 1.4–1.5 on p. 179 and deduction on p. 180.
