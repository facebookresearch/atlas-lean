# The Bellman-consistent coefficient never exceeds the density ratio

Let $M$ be a Markov decision process with finitely many states $S$ and actions $A$, real rewards
and real transition values, let $\gamma$ be a real number, $\pi$ a stochastic policy and
$\mathcal{F}$ a class of functions $S \times A \to \mathbb{R}$. For all distributions $\nu$ and
$\mu$ on $S \times A$,

$$
\mathscr{C}(\nu; \mu, \mathcal{F}, \pi) \le \lVert \nu / \mu \rVert_\infty
  = \sup_{(s, a)} \frac{\nu(s, a)}{\mu(s, a)},
$$

where, as in the coefficient, $0 / 0 = 0$ and $u / 0 = \infty$ for $u > 0$.

## Sources

- T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for Offline Reinforcement Learning*, NeurIPS 2021, arXiv:2106.06926v6, Section 2, the inequality after Definition 1, stated there for every policy and every class.
