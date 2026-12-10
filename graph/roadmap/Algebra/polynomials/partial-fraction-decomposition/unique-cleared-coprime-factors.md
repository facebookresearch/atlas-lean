# Uniqueness after clearing a finite family of coprime denominators

Let $R$ be a commutative ring with identity. Let $S$ be a finite subset of an index set $I$, and let $(g_i)_{i\in I}$ be polynomials over $R$. For $i\in S$ assume $g_i$ is monic. For each pair of distinct indices $i,k\in S$ assume there are $u,v\in R[X]$ with $ug_i+vg_k=1$. Put $D=\prod_{i\in S}g_i$ and $D_i=\prod_{k\in S\setminus\{i\}}g_k$. Let $q,q'\in R[X]$ and let $(r_i)_{i\in I},(r'_i)_{i\in I}$ be polynomial families with $\deg r_i,\deg r'_i<\deg g_i$ for $i\in S$. If

$$
qD+\sum_{i\in S}r_iD_i=q'D+\sum_{i\in S}r'_iD_i,
$$

then $q=q'$ and $r_i=r'_i$ for every $i\in S$. There is no conclusion about indices outside $S$. Empty products are $1$, empty sums are $0$, and $\deg 0=-\infty$.

## Sources

- Guoce Xin, [*A Fast Algorithm for Partial Fraction Decompositions*](https://arxiv.org/pdf/math/0408189v1), arXiv:math/0408189v1, §2, Lemma 2.3, p. 3, and the proof of Theorem 2.4, p. 4, for the coefficient-field case after multiplication by the denominator; the ring statement does not require the coefficients to form a field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.quo_mul_prod_add_sum_rem_mul_prod_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/PartialFractions.lean#L196 "Polynomial.quo_mul_prod_add_sum_rem_mul_prod_unique").
