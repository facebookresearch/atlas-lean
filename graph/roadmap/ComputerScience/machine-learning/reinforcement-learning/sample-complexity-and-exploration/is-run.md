# Runs of LSVI-UCB

Let $H$ be the horizon, $\phi$ a feature map into
$\mathbb{R}^\iota$, $r_h$ the rewards of the stages $h < H$, $\lambda \in \mathbb{R}$ and
$(\beta_k)_k$ bonus multipliers. A history $\omega$, $\omega(k, h) = (x^k_h, a^k_h)$ with episodes
and stages numbered from $0$, is a run of LSVI-UCB for $K$ episodes if, in every episode $k < K$
and at every stage $h < H$, the action is greedy for the optimistic action values of episode $k$:

$$Q^k_h(x^k_h, b) \le Q^k_h(x^k_h, a^k_h) \qquad \text{for every action } b,$$

where $Q^k_h$ comes from the backward sweep over the episodes $\tau < k$ of $\omega$. The
definition constrains only the actions: the initial states $x^k_0$ are arbitrary, as when an
adversary chooses them, and the next states $x^k_{h+1}$ are the ones the environment returns,
which an episodic Markov decision process draws from its transition kernel at
$(x^k_h, a^k_h)$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Section 2 (the protocol) and Algorithm 1, lines 1–8.
