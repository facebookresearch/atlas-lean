# Recognizing both roots of a quadratic after changing coefficients

Let $T$ be a commutative ring with identity and let $S$ be an integral domain equipped with a $T$-algebra structure. Write $\bar t$ for the image of $t\in T$ in $S$. Take $a,b,c\in T$ with $\bar a\ne 0$, and let $u,v\in S$.

The multiset of roots in $S$ of $\bar aX^2+\bar bX+\bar c$ consists of $u$ and $v$, counted with multiplicity, if and only if

$$\bar b=-\bar a(u+v)\qquad\text{and}\qquad\bar c=\bar a\,uv.$$

These identities say precisely that the polynomial in $S[X]$ equals $\bar a(X-u)(X-v)$. When $u=v$, the criterion requires a double root, not just a single vanishing evaluation. Roots are taken after the coefficients are mapped: the coefficient map need not be injective, and its image of $a$ need not be a unit.

## Related results

- [Coefficients of a product of affine linear polynomials](prod-c-add-x-mul-c-coeff.md) gives coefficients when the affine factors are already specified.
- [Viète’s formulas for a product of linear factors](https://github.com/facebookresearch/atlas-lean/blob/31dd9b38c2029fb9976be554446236d521f6ce95/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/vieta.md) gives the signed elementary symmetric coefficients of a monic product.
- [A quadratic with a root in its coefficient field splits](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/quadratic-root.md) tests splitting over a field, without prescribing the two roots.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), p. 79, between Remark 5.37 and Theorem 5.38. The displayed formula there computes the coefficients of a monic polynomial from a given splitting into linear factors over a ring containing the coefficient ring. The converse and the statement for a possibly noninjective coefficient map are not attributed to that formula.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/SmallDegreeVieta.lean#L87 "Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero").
