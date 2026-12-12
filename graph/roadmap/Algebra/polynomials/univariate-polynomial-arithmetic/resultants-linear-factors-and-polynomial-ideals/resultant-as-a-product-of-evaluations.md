# Evaluation at the roots of a split polynomial computes the resultant

Let $R$ be a commutative integral domain. Suppose $f\in R[X]$ splits in $R[X]$ as a product of constants and monic linear factors. Let $g\in R[X]$ and $n\geq d(g)$, where $d$ is ordinary degree on nonzero polynomials and $d(0)=0$. If $a$ is the leading coefficient of $f$, then

$$
\operatorname{Res}_{d(f),n}(f,g)=a^n\prod_{\alpha\in\operatorname{roots}_R(f)}g(\alpha).
$$

The product runs over the multiset of roots, so a multiple root contributes repeatedly. For $f=0$ the root multiset is empty and its leading coefficient is zero; the conventions are that the empty product and $0^0$ equal $1$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 4, Proposition 4.35(b), p. 58, for nonzero polynomials over a field in a splitting field and $n=\deg g$. The integral-domain statement with a freely chosen upper bound and the zero case are not in the source.
- Pinned Mathlib: [Polynomial.resultant_eq_prod_eval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L474 "Polynomial.resultant_eq_prod_eval").
