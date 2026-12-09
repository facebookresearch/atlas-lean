# Smoothing laws of PD hidden Markov models

This page concerns the Poisson-Dirichlet hidden Markov model observed through unlabelled partitions at times $t_0<\dots<t_N$. It asks in what form the law of the latent signal at an observation time can be computed, given all the data, both past and future.

**Setting.** Let $\nabla_\infty=\{x_1\ge x_2\ge\dots\ge0,\ \sum_i x_i\le1\}$ be the ranked infinite simplex and $\mathrm{PD}=\mathrm{PD}(\sigma,\theta)$ the two-parameter Poisson-Dirichlet law on it ($0\le\sigma<1$, $\theta>-\sigma$). This is the law of the decreasing rearrangement of $W_1=V_1$, $W_i=V_i\prod_{j<i}(1-V_j)$, with independent $V_i\sim\mathrm{Beta}(1-\sigma,\theta+i\sigma)$. The latent signal $X=(X(t))_{t\ge0}$ is a two-parameter Poisson-Dirichlet diffusion, a stationary reversible Markov process on $\nabla_\infty$ with invariant law $\mathrm{PD}$. It is the infinite-alleles limit of Wright-Fisher frequency dynamics, and $\sigma=0$ gives the Ethier-Kurtz infinitely-many-neutral-alleles model. At times $t_0<\dots<t_N$ one observes only the unlabelled partition $\Pi^k$ of a sample of size $n_k$ drawn exchangeably from $X(t_k)$ (paintbox sampling), and $\Pi^{0:N}=(\Pi^0,\dots,\Pi^N)$. For a partition $\lambda$, $\mathrm{PD}^\lambda$ denotes the posterior of $\mathrm{PD}$ given a sample with unlabelled partition $\lambda$. The smoothing law of $X(t_k)$ is its conditional law given all the observations $\Pi^{0:N}$. Mixture weights $w_\lambda$ are nonnegative and sum to one.

**Theorem.** Let $\mathcal F$ be the family of finite mixtures $\sum_{\lambda\in\Lambda}w_\lambda\,\mathrm{PD}^\lambda$ over finite sets $\Lambda$ of partitions. Then for every $k<N$ the smoothing law of $X(t_k)$ given $\Pi^{0:N}$ lies in $\mathcal F$ (Theorem 4).

## Proof idea

Smoothing combines the forward filtering pass with a backward cost-to-go recursion of the same form (Proposition 6).

## Sources

- M. Dalla Pria, M. Ruggiero and D. Spanò, "Exact inference via quasi-conjugacy in two-parameter Poisson–Dirichlet hidden Markov models", Journal of the American Statistical Association (2026), 1–12, <https://doi.org/10.1080/01621459.2026.2676717>. Numbering as in the preprint arXiv:2512.22098v4, <https://arxiv.org/abs/2512.22098v4>: Theorem 4.
