# Uniqueness of partial fractions with two fixed denominators

Let $R$ be a commutative ring with identity, and let $K$ be a field with an injective unital ring map $R[X]\to K$. Identify each polynomial with its image in $K$. Suppose $g,h\in R[X]$ are monic and coprime in the Bézout sense: $ug+vh=1$ for some $u,v\in R[X]$. For $i=1,2$, take $q_i,r_i,t_i\in R[X]$ with $\deg r_i<\deg g$ and $\deg t_i<\deg h$. If

$$
q_1+\frac{r_1}{g}+\frac{t_1}{h}=q_2+\frac{r_2}{g}+\frac{t_2}{h}
$$

in $K$, then $q_1=q_2$, $r_1=r_2$ and $t_1=t_2$ as polynomials. The zero polynomial has degree $-\infty$.

## Sources

- Guoce Xin, [*A Fast Algorithm for Partial Fraction Decompositions*](https://arxiv.org/pdf/math/0408189v1), arXiv:math/0408189v1, §2, Lemma 2.3, p. 3, for the unique polynomial part and degree-bounded numerators over a coefficient field; the pinned statement allows any field containing the polynomial ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.quo_add_rem_div_add_rem_div_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/PartialFractions.lean#L490 "Polynomial.quo_add_rem_div_add_rem_div_unique"), with [faithfulSMul_iff_algebraMap_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Basic.lean#L328 "faithfulSMul_iff_algebraMap_injective") for faithfulness of the scalar action.
