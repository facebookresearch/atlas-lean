# Single-policy concentrability bounds the Bellman-consistent coefficient at the occupancy

Let $M$ be a Markov decision process with finitely many states $S$ and actions $A$, real rewards
and transition probabilities, let $0 \le \gamma < 1$, let $\sigma : S \to A$ be a deterministic
policy, read as a stochastic one, $s_0$ a state, $\mu$ a distribution on $S \times A$ and
$\mathcal{F}$ a class of functions $S \times A \to \mathbb{R}$. With $d_\sigma$ the normalized
discounted state-action occupancy of $\sigma$ from $s_0$,

$$
\mathscr{C}(d_\sigma; \mu, \mathcal{F}, \sigma) \le C^\sigma
  = \sup_{(s, a)} \frac{d_\sigma(s, a)}{\mu(s, a)},
$$

the single-policy concentrability coefficient of $\sigma$ from $s_0$
(`singlePolicyConcentrability`, with $0 / 0 = 0$ and $u / 0 = \infty$ for $u > 0$). So a finite
single-policy concentrability coefficient keeps the Bellman-consistent coefficient at the
occupancy finite, for every class $\mathcal{F}$.

## Sources

- T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for Offline Reinforcement Learning*, NeurIPS 2021, arXiv:2106.06926v6, Section 2, the inequality after Definition 1, here with $\nu = d_\sigma$. The source does not compare the coefficient with single-policy concentrability.
