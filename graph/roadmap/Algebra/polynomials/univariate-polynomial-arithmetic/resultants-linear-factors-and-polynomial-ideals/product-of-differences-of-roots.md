# The resultant of split monic polynomials is a product of root differences

Let $f,g\in K[X]$ be monic polynomials over a field $K$, both splitting in $K[X]$. List their roots in $K$ with multiplicity as $\alpha_1,\ldots,\alpha_m$ and $\beta_1,\ldots,\beta_n$. At their actual degrees,

$$
\operatorname{Res}(f,g)=\prod_{i=1}^{m}\prod_{j=1}^{n}(\alpha_i-\beta_j).
$$

If either monic polynomial is $1$, the product is empty.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 4, appendix on resultants, p. 58, definition immediately before Proposition 4.35, specialized to two monic polynomials split over the coefficient field.
- Pinned Mathlib: [Polynomial.resultant_eq_prod_roots_sub](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L401 "Polynomial.resultant_eq_prod_roots_sub").
