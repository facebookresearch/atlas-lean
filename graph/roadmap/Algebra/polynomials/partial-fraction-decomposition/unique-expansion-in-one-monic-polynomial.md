# Uniqueness of the expansion in powers of one monic polynomial

Let $R$ be a commutative ring with identity, $g\in R[X]$ monic and $n\ge0$ an integer. Suppose $q,q'\in R[X]$ and two lists of polynomials $(r_j)_{0\le j<n}$ and $(r'_j)_{0\le j<n}$ satisfy $\deg r_j,\deg r'_j<\deg g$. If

$$
qg^n+\sum_{0\le j<n}r_jg^j=q'g^n+\sum_{0\le j<n}r'_jg^j,
$$

then $q=q'$ and $r_j=r'_j$ for every $0\le j<n$. The zero polynomial has degree $-\infty$.

## Sources

- Guoce Xin, [*A Fast Algorithm for Partial Fraction Decompositions*](https://arxiv.org/pdf/math/0408189v1), arXiv:math/0408189v1, §2, Theorem 2.2, p. 3, and the paragraph before Lemma 2.5, p. 5: polynomial division and expansion at powers of a monic irreducible over a field; the pinned statement allows a general monic polynomial and a ring of coefficients.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.quo_mul_pow_add_sum_rem_mul_pow_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/PartialFractions.lean#L120 "Polynomial.quo_mul_pow_add_sum_rem_mul_pow_unique").
