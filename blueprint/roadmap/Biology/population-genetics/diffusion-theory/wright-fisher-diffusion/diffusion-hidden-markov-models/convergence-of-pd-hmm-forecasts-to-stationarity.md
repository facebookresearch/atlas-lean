# Convergence of PD-HMM forecasts to stationarity

This page concerns forecasts in the Poisson-Dirichlet hidden Markov model, meaning the law of the latent signal at a time beyond the last observation, given all observed partitions. It asks how these forecasts behave as the time horizon grows.

**Setting.** Let $\nabla_\infty=\{x_1\ge x_2\ge\dots\ge0,\ \sum_i x_i\le1\}$ be the ranked infinite simplex and $\mathrm{PD}=\mathrm{PD}(\sigma,\theta)$ the two-parameter Poisson-Dirichlet law on it ($0\le\sigma<1$, $\theta>-\sigma$). This is the law of the decreasing rearrangement of $W_1=V_1$, $W_i=V_i\prod_{j<i}(1-V_j)$, with independent $V_i\sim\mathrm{Beta}(1-\sigma,\theta+i\sigma)$. The latent signal $X=(X(t))_{t\ge0}$ is a two-parameter Poisson-Dirichlet diffusion, a stationary reversible Markov process on $\nabla_\infty$ with invariant law $\mathrm{PD}$. It is the infinite-alleles limit of Wright-Fisher frequency dynamics, and $\sigma=0$ gives the Ethier-Kurtz infinitely-many-neutral-alleles model. At times $t_0<\dots<t_N$ one observes only the unlabelled partition $\Pi^k$ of a sample of size $n_k$ drawn exchangeably from $X(t_k)$ (paintbox sampling), and $\Pi^{0:N}=(\Pi^0,\dots,\Pi^N)$. The forecast with horizon $h\ge0$ is the conditional law $\nu_h$ of $X(t_N+h)$ given $\Pi^{0:N}$. Its total variation distance to $\mathrm{PD}$ is $\sup_A|\nu_h(A)-\mathrm{PD}(A)|$ over measurable $A\subseteq\nabla_\infty$.

**Proposition.** Forecasts converge to $\mathrm{PD}$ in total variation as the horizon grows (Corollary 1).

## Sources

- M. Dalla Pria, M. Ruggiero and D. Spanò, "Exact inference via quasi-conjugacy in two-parameter Poisson–Dirichlet hidden Markov models", Journal of the American Statistical Association (2026), 1–12, <https://doi.org/10.1080/01621459.2026.2676717>. Numbering as in the preprint arXiv:2512.22098v4, <https://arxiv.org/abs/2512.22098v4>: Corollary 1.
