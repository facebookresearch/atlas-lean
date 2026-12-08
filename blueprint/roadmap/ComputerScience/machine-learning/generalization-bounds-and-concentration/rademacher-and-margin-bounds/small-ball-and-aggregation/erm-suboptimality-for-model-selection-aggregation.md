# Suboptimality of selectors for model-selection aggregation

In Juditsky, Rigollet, and Tsybakov's Gaussian vector model for model-selection aggregation over $M \ge 2$ canonical basis vectors, every selector restricted to the discrete dictionary $\{e_1, \dots, e_M\}$ (including ERM) incurs expected excess risk at least $c \sigma \sqrt{\log(M)/n}$, strictly slower than the minimax optimal $O(\sigma^2 \log(M)/n)$ aggregation rate.

Let $n \ge 1$, $M \ge 2$, and $\sigma > 0$. Consider the Gaussian vector model on $\mathbb{R}^M$ with quadratic loss $Q(z, \theta) = \frac{1}{2} \theta^\top \theta - z^\top \theta$, dictionary $\mathcal{E}_M = \{e_1, \dots, e_M\}$ (the canonical basis of $\mathbb{R}^M$), and i.i.d. observations $Z_1, \dots, Z_n \sim P_k = \mathcal{N}\bigl(e_k \frac{\sigma}{2} \sqrt{\frac{\log M}{n}},\, \sigma^2 I_M\bigr)$ indexed by $k \in \{1, \dots, M\}$, with expected risk $R_k(\theta) = \mathbb{E}_{Z \sim P_k}[Q(Z, \theta)]$.

Then (Juditsky–Rigollet–Tsybakov Proposition 2.1) there exists a universal constant $c > 0$ such that every measurable **selector** $\hat{\theta}_n : (\mathbb{R}^M)^n \to \mathcal{E}_M$ (in particular, empirical risk minimization over $\mathcal{E}_M$) satisfies

$$
\inf_{\hat{\theta}_n \in \mathcal{E}_M} \max_{1 \le k \le M} \left(\mathbb{E}_{P_k^{\otimes n}}\bigl[R_k(\hat{\theta}_n)\bigr] - \min_{1 \le j \le M} R_k(e_j)\right) \ge c \sigma \sqrt{\frac{\log M}{n}}.
$$

Because a selector is constrained to output a vertex of the non-convex discrete dictionary $\mathcal{E}_M$, it cannot exploit the strong convexity of the quadratic loss to achieve the fast $O(\sigma^2 \log(M)/n)$ rate attained by improper convex-combination aggregators such as mirror averaging and $Q$-aggregation.

## Depends on

- [Model-selection, convex, and linear aggregation problems](statistical-aggregation-problems.md)

## Proof depends on

- [Model-selection, convex, and linear aggregation problems](statistical-aggregation-problems.md)

## Sources

- A. Juditsky, P. Rigollet, and A. B. Tsybakov, *Learning by mirror averaging*, The Annals of Statistics 36(5) (2008), 2183–2206, Proposition 2.1. <https://doi.org/10.1214/07-AOS546>
- G. Lecué and P. Rigollet, *Optimal learning with Q-aggregation*, The Annals of Statistics 42(1) (2014), 211–224, Section 1. <https://doi.org/10.1214/13-AOS1190>
