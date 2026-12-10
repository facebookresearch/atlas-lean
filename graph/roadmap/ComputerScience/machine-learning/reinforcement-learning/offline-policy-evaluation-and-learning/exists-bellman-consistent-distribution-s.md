# The Bellman-consistent coefficient can stay at most 1 as the density ratio grows

There are a Markov decision process $M$ with two states, one action, rewards in $[0, 1]$ and
transition probabilities, a stochastic policy $\pi$ and a function
$f : S \times A \to [0, V_{\max}]$, where $\gamma = 1/2$, $R_{\max} = 1$ and
$V_{\max} = R_{\max} / (1 - \gamma) = 2$, with the following property. For every real $K$ there
are distributions $\nu$ and $\mu$ on $S \times A$ such that $\mu$ charges every pair,
$\lVert \nu / \mu \rVert_\infty \ge K$, $\lVert f - \mathcal{T}^\pi f \rVert_{2,\mu}^2 \ne 0$ and
$\mathscr{C}(\nu; \mu, \{f\}, \pi) \le 1$. All the ratios involved have nonzero denominators, so
no convention for division by zero enters.

## Sources

- T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for Offline Reinforcement Learning*, NeurIPS 2021, arXiv:2106.06926v6, Section 2, after Definition 1: the coefficient can be tighter than $\lVert \nu / \mu \rVert_\infty$, since even disparate distributions may admit transfer when $\pi$ and $\mathcal{F}$ do not detect their difference. The source gives no example; this one is not taken from it.
