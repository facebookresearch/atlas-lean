# Uniqueness of the polynomial decomposition for coprime powers

Let $R$ be a commutative ring with identity. Let $S$ be a finite subset of an index set $I$, and let $(g_i)_{i\in I}$ be polynomials over $R$. For $i\in S$ assume $g_i$ is monic. For each pair of distinct indices $i,k\in S$ assume there are $u,v\in R[X]$ with $ug_i+vg_k=1$. Given nonnegative integer exponents $(n_i)_{i\in I}$, put $D=\prod_{i\in S}g_i^{n_i}$ and $D_i=\prod_{k\in S\setminus\{i\}}g_k^{n_k}$. Let $q,q'$ and $r_{ij},r'_{ij}$ be polynomials over $R$, with the two families indexed by $i\in I$, $0\le j<n_i$. Suppose $\deg r_{ij},\deg r'_{ij}<\deg g_i$ whenever $i\in S$. If

$$
qD+\sum_{i\in S}\sum_{0\le j<n_i} r_{ij}g_i^j D_i
=q'D+\sum_{i\in S}\sum_{0\le j<n_i} r'_{ij}g_i^j D_i,
$$

then $q=q'$ and $r_{ij}=r'_{ij}$ for all $i\in S$, $0\le j<n_i$. Empty products are $1$, empty sums are $0$, and $\deg 0=-\infty$.

## Sources

- Guoce Xin, [*A Fast Algorithm for Partial Fraction Decompositions*](https://arxiv.org/pdf/math/0408189v1), arXiv:math/0408189v1, §2, Lemma 2.3, p. 3, and the paragraph before Lemma 2.5, p. 5, for uniqueness of the expansion over a field with positive powers of monic irreducibles. The pinned statement allows monic factors that are merely pairwise coprime over a commutative ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/PartialFractions.lean#L293 "Polynomial.quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique").
