# Optimal policy of a model of a contextual decision process

Let $M$ be a model of a
contextual decision process on contexts $\mathcal{X}$, whose singletons are measurable, and
actions $\mathcal{A}$. A deterministic
policy $\pi : \mathcal{X} \to \mathcal{A}$ is an optimal policy of $M$ if it is greedy for the
optimal action value of $M$:

$$
Q_M(x, a) \le Q_M(x, \pi(x)) \quad \text{for every context } x \text{ and action } a.
$$

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 2.2, footnote 4 ($\pi_M(x) = \operatorname{argmax}_a Q_M(x, a)$).
