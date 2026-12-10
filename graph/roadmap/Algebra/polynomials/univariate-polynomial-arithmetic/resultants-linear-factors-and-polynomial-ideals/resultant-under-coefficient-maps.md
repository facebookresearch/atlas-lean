# Coefficient maps preserve the resultant at fixed sizes

Let $\varphi:R\to S$ be a unital homomorphism of commutative rings, let $f,g\in R[X]$, and write $\varphi_*f,\varphi_*g$ for their coefficientwise images in $S[X]$. For all $m,n\geq 0$,

$$
\operatorname{Res}_{m,n}(\varphi_*f,\varphi_*g)=\varphi\bigl(\operatorname{Res}_{m,n}(f,g)\bigr).
$$

The same two sizes are used on both sides, even if a leading coefficient maps to zero.

## Sources

- The Stacks Project, *Commutative Algebra*, [Example 10.143.12 (Tag 00UA)](https://stacks.math.columbia.edu/tag/00UA), revision 58aa52616ac4dd2abbe09658e4f090f126371076, for reduction of the Sylvester matrix for two universal monic polynomials to a residue field. The unrestricted ring homomorphism and arbitrary sizes are not stated in that example.
- J. S. Milne, [*Algebraic Geometry*](https://www.jmilne.org/math/CourseNotes/AG.pdf), v6.10 (11 November 2024), Chapter 7, §d, p. 166, for the determinant as a polynomial in the coefficients.
- Pinned Mathlib: [Polynomial.resultant_map_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L137 "Polynomial.resultant_map_map").
