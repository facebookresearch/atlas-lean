# Pseudo-expectation Gauss–Seidel solver for SNP-BLUP

Let $n \ge 1$ and $p$ be natural numbers, $Z \in \mathbb{R}^{n \times p}$, $y \in \mathbb{R}^n$, $\sigma_\beta^2 > 0$, $\sigma_e^2 > 0$ and $\lambda = \sigma_e^2/\sigma_\beta^2$. For $\theta = (\mu, \beta) \in \mathbb{R} \times \mathbb{R}^p$ let $r(\theta) = y - \mathbf{1}\mu - Z\beta$ be its [residual](residual.md) and $Q_\lambda$ the [objective](objective.md). Call a state $s = (\mu, \beta, r)$ *consistent* if $r = r(\mu, \beta)$. Then:

1. $Q_\lambda(\theta) = \sum_i r(\theta)_i^2 + \lambda \sum_j \beta_j^2$ for every $\theta$, and $Q_\lambda$ is strictly convex on $\mathbb{R} \times \mathbb{R}^p$.
2. For every consistent state $s$ and marker $j$, $\sum_i Z_{ij}^2 + \lambda > 0$, and the [marker step](marker-step.md) $t$ at $j$ is consistent, its effect $\beta_j$ minimizes $b \mapsto Q_\lambda(\mu, \beta \text{ with } \beta_j = b)$, and $Q_\lambda(t) \le Q_\lambda(s)$.
3. For every consistent state $s$, the [intercept step](intercept-step.md) $t$ is consistent, its intercept minimizes $\mu' \mapsto Q_\lambda(\mu', \beta)$, and $Q_\lambda(t) \le Q_\lambda(s)$.
4. $\theta$ minimizes $Q_\lambda$ if and only if $(\mu, \beta)$ solves Henderson's mixed-model equations with fixed-effect design $\mathbf{1}$, random-effect design $Z$, $G = \sigma_\beta^2 I$ and $R = \sigma_e^2 I$.
5. $Q_\lambda$ has a unique minimizer $\theta^*$, and for every sequence of marker permutations and every consistent initial state, the [iterates](iterates.md) are consistent, $Q_\lambda$ is non-increasing along them, and their parameters converge to $\theta^*$.
6. For every $X \in \mathbb{R}^{n \times q}$ with $X^\top X$ invertible, if $n > 1$ and $\operatorname{tr}(Z^\top S Z) > 0$ for the [absorption matrix](absorption.md) $S = I - X(X^\top X)^{-1}X^\top$, then for every permutation and state the [pseudo-expectation sweep](pseudo-sweep.md) returns the [sweep](sweep.md) $t$ together with $\big((Z^\top S y)^\top \beta_t / \operatorname{tr}(Z^\top S Z),\ y^\top r_t / (n - 1)\big)$, where $\beta_t$ and $r_t$ are the effects and residual of $t$.
7. When $X = \mathbf{1}$, $Z^\top S y = Z^\top(y - \bar y\,\mathbf{1})$ and $\operatorname{tr}(Z^\top S Z) = \sum_j \sum_i (Z_{ij} - \bar z_j)^2$, where $\bar y$ and $\bar z_j$ are the means of $y$ and of the $j$-th column of $Z$.
8. For every $K$, assignment of individuals to environments, marker $j$, positive definite $R \in \mathbb{R}^{n \times n}$ and $G \in \mathbb{R}^{K \times K}$, residual $r$ and effect vector $b \in \mathbb{R}^K$: with $W$ the [environment design](environment-design.md) of $j$ and $b'$ the [block marker step](block-marker-step.md), $(W^\top R^{-1} W + G^{-1})\,b' = W^\top R^{-1} r + W^\top R^{-1} W b$; the updated residual $r - W(b' - b)$ equals $r + Wb - Wb'$; and $b'$ minimizes $t \mapsto (r + Wb - Wt)^\top R^{-1} (r + Wb - Wt) + t^\top G^{-1} t$.

## Sources

- A. Xavier, D. E. Runcie and D. Habier, *Megavariate methods capture complex genotype-by-environment interactions*, Genetics (2024), <https://doi.org/10.1093/genetics/iyae179>, PMCID PMC12005252 (Efficient solvers, equations (31)–(41)).
