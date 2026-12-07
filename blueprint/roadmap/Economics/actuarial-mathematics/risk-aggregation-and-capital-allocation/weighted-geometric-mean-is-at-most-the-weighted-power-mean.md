# The weighted geometric mean is at most the weighted power mean

Let $\theta_1, \dots, \theta_n > 0$ with $\sum_i \theta_i = 1$, let $u_1, \dots, u_n > 0$ and $r > 0$. Then

$$u_1^{\theta_1} \cdots u_n^{\theta_n} \le \bigl(\theta_1 u_1^r + \dots + \theta_n u_n^r\bigr)^{1/r}.$$

## Depends on

None. The statement uses only real numbers and powers.

## Proof depends on

- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md): applied to the convex function $\varphi = -\log$ (extended to a convex function on $\mathbb R$ that agrees with $-\log$ on $[\min_i u_i^r, \infty)$) and the random variable taking the value $u_i^r$ with probability $\theta_i$, it gives $\sum_i \theta_i \log u_i^r \le \log \sum_i \theta_i u_i^r$. Exponentiating and taking the $1/r$-th power gives the inequality.

## Sources

- Mathlib, [`Real.geom_mean_le_arith_mean_weighted`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/MeanInequalities.lean#L128-L130), module `Mathlib.Analysis.MeanInequalities`: the statement is its instance with $z_i = u_i^r$, followed by the $1/r$-th power.
- Y. Chen and S. Shneer, "Risk aggregation and stochastic dominance for a class of heavy-tailed distributions", *ASTIN Bulletin*, 2026, <https://doi.org/10.1017/asb.2025.10053>, Section 4, proof of Theorem 2 (the monotonicity of generalized means in $r$, used there for $M_0 \le M_r$).
