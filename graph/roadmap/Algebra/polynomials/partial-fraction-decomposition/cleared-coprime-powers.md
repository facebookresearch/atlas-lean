# Polynomial decomposition for powers of coprime monic factors

Let $R$ be a nonzero commutative ring with identity. Let $S$ be a finite subset of an index set $I$, and let $(g_i)_{i\in I}$ be polynomials over $R$. For $i\in S$ assume $g_i$ is monic. For each pair of distinct indices $i,k\in S$ assume there are $u,v\in R[X]$ with $ug_i+vg_k=1$. Given nonnegative integer exponents $(n_i)_{i\in I}$, put $D=\prod_{i\in S}g_i^{n_i}$ and $D_i=\prod_{k\in S\setminus\{i\}}g_k^{n_k}$. For every $f\in R[X]$ there are $q\in R[X]$ and polynomials $r_{ij}\in R[X]$ indexed by $i\in I$, $0\le j<n_i$, such that $\deg r_{ij}<\deg g_i$ when $i\in S$ and

$$
f=qD+\sum_{i\in S}\sum_{0\le j<n_i}r_{ij}g_i^j D_i.
$$

Empty products are $1$, empty sums are $0$, and $\deg 0=-\infty$.

## Sources

- Guoce Xin, [*A Fast Algorithm for Partial Fraction Decompositions*](https://arxiv.org/pdf/math/0408189v1), arXiv:math/0408189v1, §2, Lemma 2.3, p. 3, and the paragraph before Lemma 2.5, p. 5, for existence of the expansion over a field with positive powers of monic irreducibles. The pinned statement allows monic factors that are merely pairwise coprime over a commutative ring.
- Joel Feldman, Andrew Rechnitzer and Elyse Yeager, [*CLP-2 Integral Calculus*](https://personal.math.ubc.ca/~CLP/CLP2/clp_2_ic_text.pdf), 16 August 2024, §1.10.2, equation (1.10.8), p. 160, and the regrouping on p. 161, for repeated real linear factors and a proper fraction; not the general coefficient-ring statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/PartialFractions.lean#L263 "Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow").
