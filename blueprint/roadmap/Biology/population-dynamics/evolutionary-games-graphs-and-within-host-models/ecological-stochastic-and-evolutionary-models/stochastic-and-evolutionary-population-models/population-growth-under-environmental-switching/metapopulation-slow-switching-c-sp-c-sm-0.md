# Metapopulation slow switching: c_sp, c_sM ≤ 0

This page concerns a metapopulation on patches linked by fixed dispersal, whose patch growth rates switch slowly between environments. It asks for the sign of the first correction, in the switching frequency $\omega$, to the metapopulation's growth rate under periodic or random switching.

**Model.** A metapopulation $x(t) \in \mathbb{R}^d_+$ (densities in $d$ patches) follows

$$x'(t) = A_{\sigma(\omega t)}\, x(t), \qquad A_\sigma = R_\sigma + L,$$

where, in each environment $\sigma \in \\{1, \dots, N\\}$, $R_\sigma$ is the diagonal matrix of per-capita growth rates of the patches and $L$ is a fixed dispersal matrix with nonnegative off-diagonal entries, so that each $A_\sigma$ is a $d \times d$ Metzler matrix. The environment $\sigma$ is either *periodic* (period $1$, spending the fraction $\alpha_i$ of each period in state $i$, visiting $1, \dots, N$ in order) or *Markovian* (a continuous-time chain with irreducible rates $\xi_{ij}$ and stationary law $\alpha$, rescaled so that $\max_j \sum_{i \ne j}\xi_{ij} = 1$, with jump matrix $Q$: $q_{ij} = \xi_{ij}$ for $i \ne j$, $q_{ii} = 1 - \sum_{j\ne i} q_{ij}$). The parameter $\omega$ is the switching frequency. The growth rate is the Lyapunov exponent $\Lambda(\omega) = \lim_t \frac1t \log\|x(t)\|$ ($\Lambda_p$ periodic, $\Lambda_M$ Markovian). Let $x_i, y_i$ be the right and left Perron eigenvectors of $A_i$ (its stable patch distribution and reproductive values), normalized by $y_i^{\mathsf T}x_i = 1$ and $\mathbf 1^{\mathsf T}x_i = 1$, where $\mathbf 1$ is the vector of ones. The first-order slow-switching coefficients, those of $\omega$ in the slow limit $\omega \to 0$, are

$$c_{sp} = \sum_{i=1}^N \ln(x_i^{\mathsf T} y_{i+1}) \quad \text{(periodic, indices mod } N\text{)}, \qquad c_{sM} = \sum_{i,j}\alpha_i q_{ij}\ln(y_j^{\mathsf T}x_i) \quad \text{(Markovian)}.$$

**Theorem.** For patch dynamics $A_\sigma = R_\sigma + L$ with diagonal growth rates $R_\sigma$ not all equal and irreducible dispersal matrix $L$: in the slow limit, if $L$ is symmetric or $d = 2$, then $c_{sp} \le 0$ and $c_{sM} \le 0$, with equality iff all $x_i$ coincide.

## Expansion

Slow switching lets the population settle into each environment's stable stage distribution $x_i$; at each switch the population must project from $x_i$ onto the new reproductive values $y_j$, costing $\ln(y_j^{\mathsf T}x_i)$ at each switch (a single term can be positive). When $L$ is symmetric or $d = 2$, the total over a cycle, $c_{sp} = \sum_i \ln(x_i^{\mathsf T}y_{i+1})$, and $c_{sM}$ are $\le 0$, which is why slow fluctuations reduce metapopulation growth.

## Sources

- Pierre Monmarché, Sebastian J. Schreiber and Édouard Strickler, "Impacts of Tempo and Mode of Environmental Fluctuations on Population Growth: Slow- and Fast-Limit Approximations of Lyapunov Exponents for Periodic and Random Environments", Bulletin of Mathematical Biology 87 (2025), 81, <https://doi.org/10.1007/s11538-025-01443-z>; numbering as in arXiv:2408.11179: Theorem 3, with the proposition for symmetric matrices (prop:slow-symmetric) and the proposition for $d = 2$ patches.
