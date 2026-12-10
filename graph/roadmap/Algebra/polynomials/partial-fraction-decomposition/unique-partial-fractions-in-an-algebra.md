# Uniqueness of partial fractions when the polynomial ring embeds in the target

Let $R$ be a commutative ring with identity. Let $S$ be a finite subset of an index set $I$, and let $(g_i)_{i\in I}$ be polynomials over $R$. For $i\in S$ assume $g_i$ is monic. For each pair of distinct indices $i,k\in S$ assume there are $u,v\in R[X]$ with $ug_i+vg_k=1$. Let $(n_i)_{i\in I}$ be nonnegative integers. Let $A$ be a commutative $R[X]$-algebra whose structure map $\varphi:R[X]\to A$ is injective. Choose a family $(v_i)_{i\in I}$ in $A$ such that $v_i\varphi(g_i)=1$ for each $i\in S$. For two choices of polynomials $q,q'$ and families $r_{ij},r'_{ij}$ over $R$, indexed by $i\in I$ and $0\le j<n_i$, assume $\deg r_{ij},\deg r'_{ij}<\deg g_i$ for $i\in S$. If the following equality holds in $A$,

$$
\varphi(q)+\sum_{i\in S}\sum_{0\le j<n_i}\varphi(r_{ij})v_i^{j+1}
=\varphi(q')+\sum_{i\in S}\sum_{0\le j<n_i}\varphi(r'_{ij})v_i^{j+1},
$$

then $q=q'$ in $R[X]$ and $r_{ij}=r'_{ij}$ for all $i\in S$, $0\le j<n_i$. Empty products are $1$, empty sums are $0$, and $\deg 0=-\infty$.

## Sources

- Guoce Xin, [*A Fast Algorithm for Partial Fraction Decompositions*](https://arxiv.org/pdf/math/0408189v1), arXiv:math/0408189v1, §2, Lemma 2.3, p. 3, and the paragraph before Lemma 2.5, p. 5, for uniqueness of the expansion over a field with positive powers of monic irreducibles. The pinned statement allows monic factors that are merely pairwise coprime over a commutative ring. For a coefficient field $k$, Xin’s target is the rational function field $k(X)=\operatorname{Frac}(k[X])$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.quo_add_sum_rem_mul_pow_inverse_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/PartialFractions.lean#L376 "Polynomial.quo_add_sum_rem_mul_pow_inverse_unique"), with [faithfulSMul_iff_algebraMap_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Basic.lean#L328 "faithfulSMul_iff_algebraMap_injective") for faithfulness of the scalar action.
