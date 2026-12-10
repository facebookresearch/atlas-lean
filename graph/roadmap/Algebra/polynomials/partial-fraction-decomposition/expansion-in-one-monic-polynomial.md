# Expansion in powers of one monic polynomial

Let $R$ be a commutative ring with identity and $1\ne0$. Given $f\in R[X]$, a monic $g\in R[X]$, and an integer $n\ge0$, there are a polynomial $q$ and polynomials $r_j$ for $0\le j<n$ such that

$$
f=qg^n+\sum_{0\le j<n}r_jg^j,\qquad \deg r_j<\deg g\quad(0\le j<n).
$$

All polynomials have coefficients in $R$. The zero polynomial has degree $-\infty$.

## Sources

- Guoce Xin, [*A Fast Algorithm for Partial Fraction Decompositions*](https://arxiv.org/pdf/math/0408189v1), arXiv:math/0408189v1, §2, Theorem 2.2, p. 3, and the paragraph before Lemma 2.5, p. 5: polynomial division and expansion at powers of a monic irreducible over a field; the pinned statement allows a general monic polynomial and a ring of coefficients.
- Joel Feldman, Andrew Rechnitzer and Elyse Yeager, [*CLP-2 Integral Calculus*](https://personal.math.ubc.ca/~CLP/CLP2/clp_2_ic_text.pdf), 16 August 2024, §1.10.2, equation (1.10.8), p. 160, and the regrouping on p. 161, for repeated real linear factors and a proper fraction; not the general coefficient-ring statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.eq_quo_mul_pow_add_sum_rem_mul_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/PartialFractions.lean#L100 "Polynomial.eq_quo_mul_pow_add_sum_rem_mul_pow").
