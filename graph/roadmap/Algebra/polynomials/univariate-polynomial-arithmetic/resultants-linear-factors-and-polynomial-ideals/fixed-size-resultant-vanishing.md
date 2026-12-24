# Common roots and vanishing leading coefficients at fixed sizes

Let $k$ be an algebraically closed field and $m,n$ positive integers. Write $f=\sum_{i=0}^{m}a_iX^i$ and $g=\sum_{j=0}^{n}b_jX^j$ in $k[X]$, allowing $a_m$ or $b_n$ to be zero. Then $\operatorname{Res}_{m,n}(f,g)$ vanishes exactly when at least one of the following holds:

- $f(\alpha)=g(\alpha)=0$ for some $\alpha\in k$;
- $a_m=b_n=0$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Polynomials in one variable over a semiring](../polynomial-ring.md)
- [Root of a polynomial](root-of-a-polynomial.md)
- [Sylvester matrix of two polynomials](sylvester-matrix-of-two-polynomials.md)
- [Resultant as a Sylvester determinant](resultant-as-a-sylvester-determinant.md)

## Proof depends on

- [The resultant vanishes when both degrees fall short](resultant-vanishes-when-both-degrees-fall-short.md)
- [Interchanging the polynomials in a resultant](interchanging-the-polynomials-in-a-resultant.md)
- [The resultant as a product of evaluations](resultant-as-a-product-of-evaluations.md)

## Informally uses

- [The factor theorem for a linear polynomial](../factor-theorem.md)
- [Zero determinant and nonzero solutions of a homogeneous system](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md)

## Sources

- J. S. Milne, [*Algebraic Geometry*](https://www.jmilne.org/math/CourseNotes/AG.pdf), v6.10 (11 November 2024), Notation, p. 6, for the algebraically closed ground field; Chapter 7, §d, Proposition 7.27 and proof, p. 166, for the criterion; the discussion and Proposition 7.28, p. 167, identify the simultaneous leading-coefficient drop. The converse argument on p. 166 assumes both top coefficients are nonzero.
- Pinned Mathlib, degree bounds and coefficients: [Polynomial.natDegree_le_iff_coeff_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Lemmas.lean#L71 "Polynomial.natDegree_le_iff_coeff_eq_zero") and [Polynomial.natDegree_eq_of_le_of_coeff_ne_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Operations.lean#L68 "Polynomial.natDegree_eq_of_le_of_coeff_ne_zero").
- Pinned Mathlib, roots and vanishing products: [Polynomial.mem_roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L107 "Polynomial.mem_roots") and [Multiset.prod_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Ring/Multiset.lean#L36 "Multiset.prod_eq_zero_iff").
