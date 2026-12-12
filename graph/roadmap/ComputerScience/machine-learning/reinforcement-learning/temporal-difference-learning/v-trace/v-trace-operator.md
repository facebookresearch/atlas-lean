# V-trace operator

Let $M$ be a [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md) with a finite set of states $X$, a finite set of actions $A$, real rewards $r(x, a)$ and transition probabilities $p(y \mid x, a)$ that are nonnegative and sum to $1$ over $y$, let $0 \le \gamma < 1$, let $\pi$ (the target policy) and $\mu$ (the behaviour policy) be [stochastic policies](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md) and let $\bar\rho \ge \bar c \ge 0$ be [real truncation levels](parameters.md). The V-trace operator $\mathcal{R}$ maps $V : X \to \mathbb{R}$ to

$$\mathcal{R}V(x) = V(x) + \mathbb{E}_\mu\Bigl[\sum_{t \ge 0} \gamma^t (c_0 \cdots c_{t-1}) \rho_t \bigl(r_t + \gamma V(x_{t+1}) - V(x_t)\bigr) \Bigm| x_0 = x, \mu\Bigr],$$

where the expectation $\mathbb{E}_\mu$ is over the [trajectory](../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md) $(x_t)_{t \ge 0}$ that $\mu$ generates, $x_0 = x$, $a_t \sim \mu(\cdot \mid x_t)$ and $x_{t+1} \sim p(\cdot \mid x_t, a_t)$, with $r_t = r(x_t, a_t)$, the truncated importance sampling weights $\rho_t = \min\bigl(\bar\rho, \pi(a_t \mid x_t)/\mu(a_t \mid x_t)\bigr)$ and $c_t = \min\bigl(\bar c, \pi(a_t \mid x_t)/\mu(a_t \mid x_t)\bigr)$, and $c_0 \cdots c_{t-1} = 1$ for $t = 0$.

## Remarks

*The source.* Espeholt and coauthors write: "Define the V-trace operator $\mathcal{R}$: $\mathcal{R}V(x) \overset{\mathrm{def}}{=} V(x) + \mathbb{E}_\mu\bigl[\sum_{t \ge 0} \gamma^t (c_0 \ldots c_{t-1}) \rho_t \bigl(r_t + \gamma V(x_{t+1}) - V(x_t)\bigr) \big| x_0 = x, \mu\bigr]$, (1) where the expectation $\mathbb{E}_\mu$ is with respect to the policy $\mu$ which has generated the trajectory $(x_t)_{t \ge 0}$, i.e., $x_0 = x$, $x_{t+1} \sim p(\cdot|x_t, a_t)$, $a_t \sim \mu(\cdot|x_t)$. Here we consider the infinite-horizon operator but very similar results hold for the $n$-step truncated operator." (supplementary material, Appendix A.1). The weights are those of Theorem 1 there, "$\rho_t = \min\bigl(\bar\rho, \frac{\pi(a_t|x_t)}{\mu(a_t|x_t)}\bigr)$ and $c_t = \min\bigl(\bar c, \frac{\pi(a_t|x_t)}{\mu(a_t|x_t)}\bigr)$ be truncated importance sampling weights, with $\bar\rho \ge \bar c$", and the reward at time $t$ is written $r(x_t, a)$ in its proof. The empty product follows the notation of Section 4.1 (p. 1409). The statement takes nonnegative truncation levels.

## Depends on

- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [History-dependent randomized policies and trajectory laws](../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
- [Parameters of V-trace](parameters.md)

## Proof depends on

None.

## Sources

- L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V. Firoiu, T. Harley, I. Dunning, S. Legg, K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL with Importance Weighted Actor-Learner Architectures*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, pp. 1407–1416, and its supplementary material; also arXiv:1802.01561v3.
