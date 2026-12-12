# V-trace operator

Let $M$ be a [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md) with a finite set of states $X$, a finite set of actions $A$, real rewards $r(x, a)$ and transition probabilities $p(y \mid x, a)$ that are nonnegative and sum to $1$ over $y$, let $0 \le \gamma < 1$, let $\pi$ (the target policy) and $\mu$ (the behaviour policy) be [stochastic policies](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md) and let $\bar\rho \ge \bar c \ge 0$ be [real truncation levels](parameters.md). The V-trace operator $\mathcal{R}$ maps $V : X \to \mathbb{R}$ to

$$\mathcal{R}V(x) = V(x) + \mathbb{E}_\mu\Bigl[\sum_{t \ge 0} \gamma^t (c_0 \cdots c_{t-1}) \rho_t \bigl(r_t + \gamma V(x_{t+1}) - V(x_t)\bigr) \Bigm| x_0 = x, \mu\Bigr],$$

where the expectation $\mathbb{E}_\mu$ is over the [trajectory](../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md) $(x_t)_{t \ge 0}$ that $\mu$ generates, $x_0 = x$, $a_t \sim \mu(\cdot \mid x_t)$ and $x_{t+1} \sim p(\cdot \mid x_t, a_t)$, with $r_t = r(x_t, a_t)$, the truncated importance sampling weights $\rho_t = \min\bigl(\bar\rho, \pi(a_t \mid x_t)/\mu(a_t \mid x_t)\bigr)$ and $c_t = \min\bigl(\bar c, \pi(a_t \mid x_t)/\mu(a_t \mid x_t)\bigr)$, and $c_0 \cdots c_{t-1} = 1$ for $t = 0$.

The ratios use the convention $z/0 = 0$, so an action that $\mu$ never takes contributes nothing. The states and actions carry their discrete $\sigma$-algebras, the sum over $t$ is the sum of a summable series and is taken to be $0$ otherwise, and the expectation is the Bochner integral, $0$ for a non-integrable integrand. The source requires $\bar\rho \ge \bar c$ and does not state $\bar c \ge 0$, which is assumed here.

## Remarks

The source's claims beyond the statement above. Espeholt and coauthors write, after defining the operator (Appendix A.1): "Here we consider the infinite-horizon operator but very similar results hold for the $n$-step truncated operator."

## Sources

- L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V. Firoiu, T. Harley, I. Dunning, S. Legg, K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL with Importance Weighted Actor-Learner Architectures*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, pp. 1407–1416, and its supplementary material; also arXiv:1802.01561v3.
