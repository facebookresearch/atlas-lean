# Partial fractions for two coprime monic denominators

Let $R$ be a commutative ring with identity, and let $K$ be a field with an injective unital ring map $R[X]\to K$. Identify each polynomial with its image in $K$. Suppose $g,h\in R[X]$ are monic and coprime in the Bézout sense: $ug+vh=1$ for some $u,v\in R[X]$. For any $f\in R[X]$ there are polynomials $q,r,t\in R[X]$ such that

$$
\frac{f}{gh}=q+\frac{r}{g}+\frac{t}{h},\qquad \deg r<\deg g,\quad\deg t<\deg h.
$$

The zero polynomial has degree $-\infty$.

## Sources

- Guoce Xin, [*A Fast Algorithm for Partial Fraction Decompositions*](https://arxiv.org/pdf/math/0408189v1), arXiv:math/0408189v1, §2, Lemma 2.3, p. 3, for existence of a polynomial part and degree-bounded numerators over a coefficient field; the pinned statement allows any field containing the polynomial ring.
- Joel Feldman, Andrew Rechnitzer and Elyse Yeager, [*CLP-2 Integral Calculus*](https://personal.math.ubc.ca/~CLP/CLP2/clp_2_ic_text.pdf), 16 August 2024, §1.10.3, Lemma 1.10.13, p. 164, for the real case with one linear factor and a bounded-degree numerator.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.div_eq_quo_add_rem_div_add_rem_div](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/PartialFractions.lean#L473 "Polynomial.div_eq_quo_add_rem_div_add_rem_div"), with [faithfulSMul_iff_algebraMap_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Basic.lean#L328 "faithfulSMul_iff_algebraMap_injective") for faithfulness of the scalar action.
