# Evaluation at the roots of a split polynomial computes the resultant

Let $R$ be an integral domain, let $f,g\in R[X]$, and let $n$ be a nonnegative integer at least the degree of $g$ (the zero polynomial counting as degree $0$). Suppose $f$ splits over $R$: it is a product of constants and linear polynomials $X+a$ with $a\in R$. Let $d$ be the degree of $f$ (again $0$ for $f=0$), let $c$ be its leading coefficient, and list its roots $\alpha_1,\ldots,\alpha_d$ in $R$, each repeated according to its multiplicity. Then the resultant with sizes $d$ and $n$ is

$$
\operatorname{Res}_{d,n}(f,g)=c^n\prod_{j=1}^{d}g(\alpha_j).
$$

## Sources

- Pinned Mathlib: [Polynomial.resultant_eq_prod_eval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L474 "Polynomial.resultant_eq_prod_eval").
