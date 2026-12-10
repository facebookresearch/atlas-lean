# Optimal scaling bounds without category gaps

This page concerns the inner problem of optimal scaling for qualitative data. In that problem, lower and upper bounds for ordered categories are chosen so that they fit a model simulation as well as possible. The page asks whether optimal bounds need a gap between adjacent categories.

**Setting.** A mechanistic model with parameters $\theta$ produces simulated readouts $y(t_i, \theta)$ at time points $t_i$, $i = 1, \dots, N$. The data are qualitative: observation $i$ belongs to category $C_{k(i)}$ of ordered categories $C_1 < \dots < C_K$. *Optimal scaling* gives each category $C_k$ a lower bound $l_k$ and an upper bound $u_k$. It then replaces observation $i$ by a surrogate datum $\tilde y_i$ with $l_{k(i)} \le \tilde y_i \le u_{k(i)}$, and it requires $u_k \le l_{k+1}$. The weights are $w_i = 1 \big/ \bigl( \tfrac{1}{2} \sum_{j=1}^{N} |y(t_j, \theta)| + \sum_{j=2}^{N} |y(t_j, \theta) - y(t_{j-1}, \theta)| + \gamma \bigr)$ with $\gamma = 10^{-10}$. They normalize by the scale and variation of the simulation, so that shrinking the simulation cannot trivially improve the fit.

**Surrogate data from bounds.** For given bounds the optimal surrogate is the projection $\tilde y_i = \min\{\max\{y(t_i, \theta), l_{k(i)}\}, u_{k(i)}\}$, so the bounds solve the *bound problem*

$$\min_{l, u} \sum_{i=1}^{N} w_i \Bigl( \max\{0, l_{k(i)} - y(t_i, \theta)\}^2 + \max\{0, y(t_i, \theta) - u_{k(i)}\}^2 \Bigr) \quad \text{s.t. } l_k \le u_k,\ u_k \le l_{k+1},$$

where the first constraint holds for $k = 1, \dots, K$ and the second for $k = 1, \dots, K-1$.

**Lemma.** The bound problem has an optimal solution with no gaps between adjacent categories, $u_k^* = l_{k+1}^*$ for $k = 1, \dots, K-1$, where $(l^*, u^*)$ denotes that optimal solution.

## Expansion

If an optimal solution had a gap $u_{k} < l_{k+1}$, every observation in category $k$ would lie strictly below $u_k$ (else raising $u_k$ to $l_{k+1}$ would lower the objective), and lowering $l_{k+1}$ to $u_k$ can only reduce penalties for category $k+1$; so closing gaps never hurts, which is the lemma.

## Sources

- L. Schmiester, D. Weindl, J. Hasenauer, "Parameterization of mechanistic models from qualitative data using an efficient optimal scaling approach", Journal of Mathematical Biology (2020), Lemma 1 (Section 2.4). <https://doi.org/10.1007/s00285-020-01522-w> (PMC7427713).
