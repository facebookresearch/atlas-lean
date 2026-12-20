# The resultant as a product of evaluations

Let $R$ be an [integral domain](../../../rings-and-fields/domain.md) and $f,g\in R[X]$ two [polynomials](../polynomial-ring.md). Write $d(h)$ for the degree of a nonzero polynomial $h$, with $d(0)=0$. Suppose that $f$ splits over $R$, meaning it is a product of constants and factors $X+a$ with $a\in R$. Let $c$ be the coefficient of $X^{d(f)}$ in $f$.

For every nonnegative integer $n$ with $d(g)\le n$, the [resultant](resultant-as-a-sylvester-determinant.md) is

$$
\operatorname{Res}_{d(f),n}(f,g)=c^n\prod_{\alpha\in Z(f)}g(\alpha),
$$

where $Z(f)$ lists the [roots](root-of-a-polynomial.md) of a nonzero $f$ in $R$ with multiplicity. For $f=0$ the list is empty and $c=0$. The empty product and $0^0$ both mean $1$.

## Sources

- Pinned Mathlib: [Polynomial.resultant_eq_prod_eval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L474 "Polynomial.resultant_eq_prod_eval").
- Conventions in the same revision: [Polynomial.Splits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L36 "Polynomial.Splits"), [Polynomial.natDegree and Polynomial.leadingCoeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L51-L56), [Polynomial.roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L55 "Polynomial.roots") and [Polynomial.count_roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L96 "Polynomial.count_roots").
