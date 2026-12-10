# Reduction of the optimal scaling bound problem

This page concerns the inner problem of optimal scaling for qualitative data. In that problem, lower and upper bounds for ordered categories are fitted to a model simulation. The page asks whether this bound problem can be solved with fewer optimization variables, both without and with a required minimal gap and category size.

**Setting.** A mechanistic model with parameters $\theta$ produces simulated readouts $y(t_i, \theta)$ at time points $t_i$, $i = 1, \dots, N$. The data are qualitative: observation $i$ belongs to category $C_{k(i)}$ of ordered categories $C_1 < \dots < C_K$. *Optimal scaling* gives each category $C_k$ a lower bound $l_k$ and an upper bound $u_k$. It then replaces observation $i$ by a surrogate datum $\tilde y_i$ with $l_{k(i)} \le \tilde y_i \le u_{k(i)}$. The weights are $w_i = 1 \big/ \bigl( \tfrac{1}{2} \sum_{j=1}^{N} |y(t_j, \theta)| + \sum_{j=2}^{N} |y(t_j, \theta) - y(t_{j-1}, \theta)| + \gamma \bigr)$ with $\gamma = 10^{-10}$. They normalize by the scale and variation of the simulation.

**Bound problems.** For given bounds the optimal surrogate is the projection $\tilde y_i = \min\{\max\{y(t_i, \theta), l_{k(i)}\}, u_{k(i)}\}$, so the bounds solve the *bound problem*

$$\min_{l, u} \sum_{i=1}^{N} w_i \Bigl( \max\{0, l_{k(i)} - y(t_i, \theta)\}^2 + \max\{0, y(t_i, \theta) - u_{k(i)}\}^2 \Bigr) \quad \text{s.t. } l_k \le u_k,\ u_k \le l_{k+1},$$

where the first constraint holds for $k = 1, \dots, K$ and the second for $k = 1, \dots, K-1$. A required minimal gap $g \ge 0$ between categories and a minimal category size $s \ge 0$ give the *gap-and-size bound problem*. It has the same objective, with the constraints $l_k + s \le u_k$ for $k = 1, \dots, K$ and $u_k + g \le l_{k+1}$ for $k = 1, \dots, K-1$. In the reduced problems below, the variables are $u_1, \dots, u_{K-1}$. The number $u_0$ is auxiliary, not the bound of a category, and $u_K$ is fixed.

**Theorem.** For the bound problem, an optimal solution is obtained by solving

$$u(\theta) = \arg\min_{u} \sum_{i=1}^{N} w_i \Bigl( \max\{0, u_{k(i)-1} - y(t_i, \theta)\}^2 + \max\{0, y(t_i, \theta) - u_{k(i)}\}^2 \Bigr) \quad \text{s.t. } u_k \le u_{k+1},$$

with $u_0 = \min_i y(t_i, \theta)$, $u_K = \max_i y(t_i, \theta)$, and setting $l_{k+1} = u_k$; this has $K - 1$ variables instead of about $2K$. With a required minimal gap $g$ and minimal category size $s$, an optimal solution of the gap-and-size bound problem is obtained by minimising $\sum_{i=1}^{N} w_i \bigl( \max\{0, u_{k(i)-1} + g - y(t_i, \theta)\}^2 + \max\{0, y(t_i, \theta) - u_{k(i)}\}^2 \bigr)$ subject to $u_k + g + s \le u_{k+1}$ for $k = 0, \dots, K-1$, with $u_0 = \min_i y(t_i, \theta) - K(g + s)$ and $u_K = \max_i y(t_i, \theta) + K(g + s)$, and setting $l_{k+1} = u_k + g$.

**Remark.** The first statement is the case $g = s = 0$ of the second. Let $d_k = u_k - u_{k-1}$ be the difference of adjacent upper bounds. Substituting $u_k = u_0 + \sum_{k' \le k} d_{k'}$ turns the order constraints into $d_k \ge 0$.

## Expansion

The reduced problem is the original restricted to the subspace $l_{k+1} = u_k$, which contains an optimum. The box-constrained difference form allows standard bound-constrained solvers, which in benchmarks made the nested inner optimization substantially faster and more robust than the original formulation.

## Sources

- L. Schmiester, D. Weindl, J. Hasenauer, "Parameterization of mechanistic models from qualitative data using an efficient optimal scaling approach", Journal of Mathematical Biology (2020), Theorem 1 (Eq. 11) and the difference reformulation (Eq. 12) in Section 2.4, Theorem 3 (Eqs. 13–14) in Section 2.5. <https://doi.org/10.1007/s00285-020-01522-w> (PMC7427713).
