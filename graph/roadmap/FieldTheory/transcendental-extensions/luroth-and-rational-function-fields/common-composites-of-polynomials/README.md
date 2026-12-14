# Common composites of polynomials

A rational function can be written in terms of either of two polynomials without being a polynomial itself. The theorem below explains when the two rational function fields have a common polynomial generator for their intersection, and how to choose one.

- [Common composite of two polynomials](common-composite.md)
- [Coprimality is preserved by polynomial substitution](coprime-substitution.md)
- [A reduced fraction with polynomial value has constant denominator](polynomial-value.md)
- [A common composite generates the field intersection](polynomial-field-generator.md)
- [A common composite of least degree generates both intersections](intersection-generator.md)

## Remarks

The source's claims beyond the statement above.

> The first two parts of Theorem 3.1 were proved by Noether
> [Noether] in the case of characteristic zero, and by McConnell
> [McConnell] in general. The third part of Theorem 3.1
> was proved by Schinzel [Schinzel, Lemma 1, p. 18].

Beals–Wetherell–Zieve, §3, remark following Corollary 3.3, p. 5 of arXiv:0707.1552v2.

## Sources

- Robert M. Beals, Joseph L. Wetherell and Michael E. Zieve, [*Polynomials with a common composite*](https://doi.org/10.1007/s11856-009-0105-y), *Israel Journal of Mathematics* **174** (2009), 93–117. Definition in §1, p. 1; Theorem 3.1 and its first proof in §3, p. 4; remark following Corollary 3.3 in §3, p. 5 of [arXiv:0707.1552v2](https://arxiv.org/pdf/0707.1552v2).
- Mathlib, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Polynomial.comp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L378), [IsCoprime.dvd_of_dvd_mul_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Coprime/Basic.lean#L98), and [Polynomial.natDegree_comp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Lemmas.lean#L372).
