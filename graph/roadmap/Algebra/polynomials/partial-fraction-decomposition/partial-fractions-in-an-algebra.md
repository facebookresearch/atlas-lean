# Partial fractions in an algebra where the factors are invertible

Let $R$ be a nonzero commutative ring with identity. Let $S$ be a finite subset of an index set $I$, and let $(g_i)_{i\in I}$ be polynomials over $R$. For $i\in S$ assume $g_i$ is monic. For each pair of distinct indices $i,k\in S$ assume there are $u,v\in R[X]$ with $ug_i+vg_k=1$. Let $(n_i)_{i\in I}$ be nonnegative integers. Let $A$ be a commutative $R[X]$-algebra with structure map $\varphi:R[X]\to A$. Choose a family $(v_i)_{i\in I}$ in $A$ such that $v_i\varphi(g_i)=1$ for each $i\in S$. For every $f\in R[X]$ there are $q\in R[X]$ and polynomials $r_{ij}$ over $R$, indexed by $i\in I$, $0\le j<n_i$, with $\deg r_{ij}<\deg g_i$ for $i\in S$, such that in $A$,

$$
\varphi(f)\prod_{i\in S}v_i^{n_i}
=\varphi(q)+\sum_{i\in S}\sum_{0\le j<n_i}\varphi(r_{ij})v_i^{j+1}.
$$

The structure map need not be injective. Empty products are $1$, empty sums are $0$, and $\deg 0=-\infty$.

## Sources

- Guoce Xin, [*A Fast Algorithm for Partial Fraction Decompositions*](https://arxiv.org/pdf/math/0408189v1), arXiv:math/0408189v1, §2, Lemma 2.3, p. 3, and the paragraph before Lemma 2.5, p. 5, for existence of the expansion over a field with positive powers of monic irreducibles. The pinned statement allows monic factors that are merely pairwise coprime over a commutative ring. For a coefficient field $k$, Xin’s target is the rational function field $k(X)=\operatorname{Frac}(k[X])$.
- Joel Feldman, Andrew Rechnitzer and Elyse Yeager, [*CLP-2 Integral Calculus*](https://personal.math.ubc.ca/~CLP/CLP2/clp_2_ic_text.pdf), 16 August 2024, §1.10.2, equation (1.10.8), p. 160, and the regrouping on p. 161, for repeated real linear factors and a proper fraction; not the general coefficient-ring statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/PartialFractions.lean#L339 "Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse").
