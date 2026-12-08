# Convexity of the optimal scaling bound problems

This page concerns the inner problem of optimal scaling for qualitative data. In that problem, lower and upper bounds for ordered categories are fitted to a model simulation. The page asks which mathematical class the formulations of this problem belong to, because the class decides which solvers find a global optimum.

**Setting.** A mechanistic model with parameters $\theta$ produces simulated readouts $y(t_i, \theta)$ at time points $t_i$, $i = 1, \dots, N$. The data are qualitative: observation $i$ belongs to category $C_{k(i)}$ of ordered categories $C_1 < \dots < C_K$. *Optimal scaling* gives each category $C_k$ a lower bound $l_k$ and an upper bound $u_k$, and it replaces observation $i$ by a surrogate datum $\tilde y_i$ in $[l_{k(i)}, u_{k(i)}]$. The weights are $w_i = 1 \big/ \bigl( \tfrac{1}{2} \sum_{j=1}^{N} |y(t_j, \theta)| + \sum_{j=2}^{N} |y(t_j, \theta) - y(t_{j-1}, \theta)| + \gamma \bigr)$ with $\gamma = 10^{-10}$. They depend on $\theta$ only, not on the bounds.

**The problems.** The *bound problem* is

$$\min_{l, u} \sum_{i=1}^{N} w_i \Bigl( \max\{0, l_{k(i)} - y(t_i, \theta)\}^2 + \max\{0, y(t_i, \theta) - u_{k(i)}\}^2 \Bigr) \quad \text{s.t. } l_k \le u_k,\ u_k \le l_{k+1},$$

where the first constraint holds for $k = 1, \dots, K$ and the second for $k = 1, \dots, K-1$. The *reduced problem* is

$$\min_{u} \sum_{i=1}^{N} w_i \Bigl( \max\{0, u_{k(i)-1} - y(t_i, \theta)\}^2 + \max\{0, y(t_i, \theta) - u_{k(i)}\}^2 \Bigr) \quad \text{s.t. } u_k \le u_{k+1},$$

in the variables $u_1, \dots, u_{K-1}$, with $u_0 = \min_i y(t_i, \theta)$ and $u_K = \max_i y(t_i, \theta)$. Its *difference reformulation* substitutes $u_k = u_0 + \sum_{k' \le k} d_{k'}$, where $d_k = u_k - u_{k-1}$. The variables are then the $d_k$, with the constraints $d_k \ge 0$.

A minimal gap $g \ge 0$ between categories and a minimal category size $s \ge 0$ give the *versions with gap and size constraints*:

- The bound problem keeps its objective, with the constraints $l_k + s \le u_k$ for $k = 1, \dots, K$ and $u_k + g \le l_{k+1}$ for $k = 1, \dots, K-1$.
- The reduced problem minimises $\sum_{i=1}^{N} w_i \bigl( \max\{0, u_{k(i)-1} + g - y(t_i, \theta)\}^2 + \max\{0, y(t_i, \theta) - u_{k(i)}\}^2 \bigr)$. Its constraints are $u_k + g + s \le u_{k+1}$ for $k = 0, \dots, K-1$, with $u_0 = \min_i y(t_i, \theta) - K(g + s)$ and $u_K = \max_i y(t_i, \theta) + K(g + s)$.
- The difference reformulation substitutes $u_k = u_0 + \sum_{k' \le k} (d_{k'} + g + s)$, with the constraints $d_k \ge 0$.

**Theorem.** The bound problem, the reduced problem and its difference reformulation (and their versions with gap and size constraints) are convex optimization problems.

## Expansion

Each summand $\max\{0, \cdot\}^2$ of an affine function of the bounds is convex, sums preserve convexity, and the constraints are linear, so any local optimizer finds a global optimum of the inner problem.

## Sources

- L. Schmiester, D. Weindl, J. Hasenauer, "Parameterization of mechanistic models from qualitative data using an efficient optimal scaling approach", Journal of Mathematical Biology (2020), Theorem 2 (Section 2.4) and the statement after Eq. 15 in Section 2.5 that problems (13)–(15) are also convex. <https://doi.org/10.1007/s00285-020-01522-w> (PMC7427713).
