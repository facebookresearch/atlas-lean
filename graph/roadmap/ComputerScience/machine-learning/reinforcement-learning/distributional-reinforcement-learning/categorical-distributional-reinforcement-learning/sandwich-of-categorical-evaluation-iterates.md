# Categorical evaluation iterates are eventually sandwiched between monotone bounds

Fix a grid $z_1 < z_2 < \dots < z_K$ with $K \ge 2$. Let $\eta_t$ be the iterates of [sample-based categorical policy evaluation with mixture updates](../categorical-distributional-reinforcement-learning/categorical-evaluation-with-mixture-updates.md) for a policy $\pi$ and discount $\gamma \in [0,1)$. Assume the state and action sets are finite and nonempty and the sampling and measurability conditions of the algorithm hold. Each initial law is supported in $[z_1,z_K]$, not necessarily on the grid.

The step size $\alpha_t(x,a) \in [0,1]$ is zero unless the state–action pair $(x,a)$ is selected at time $t$. Assume the Robbins–Monro conditions: for some deterministic $C < \infty$, almost surely every pair $(x,a)$ satisfies

$$\sum_{t=0}^\infty \alpha_t(x,a) = \infty, \qquad \sum_{t=0}^\infty \alpha_t(x,a)^2 < C.$$

Let $L_k$ and $U_k$ be the [averaged projected iterates](../categorical-distributional-reinforcement-learning/monotone-averaged-projected-iterates.md) starting from point masses at $z_1$ and $z_K$, respectively. Write $\preceq$ for [stochastic dominance](../categorical-distributional-reinforcement-learning/categorical-operators-are-monotone.md) at every state–action pair. Then for every integer $k \ge 0$ there is an almost surely finite random time $T_k$ such that, almost surely,

$$L_k \preceq \eta_t \preceq U_k \quad \text{for all } t > T_k.$$

## Depends on

- [Sample-based categorical evaluation and Q-learning with mixture updates](../categorical-distributional-reinforcement-learning/categorical-evaluation-with-mixture-updates.md)
- [Averaged projected iterates from the grid endpoints converge monotonically](../categorical-distributional-reinforcement-learning/monotone-averaged-projected-iterates.md)
- [Distributional Bellman and categorical operators are monotone for stochastic dominance](../categorical-distributional-reinforcement-learning/categorical-operators-are-monotone.md)

## Proof depends on

- [Distributional Bellman and categorical operators are monotone for stochastic dominance](../categorical-distributional-reinforcement-learning/categorical-operators-are-monotone.md)
- [The sampled projected categorical target is conditionally unbiased](../categorical-distributional-reinforcement-learning/sampled-categorical-target-is-unbiased.md)
- [Square-integrable noise satisfies the contract](../../stochastic-approximation-and-q-learning/noise-averaging/of-mem-lp.md)
- [Almost sure convergence of scalar noise averages to zero](../../stochastic-approximation-and-q-learning/noise-averaging/ae-tendsto-zero.md)
- [Averaged projected iterates from the grid endpoints converge monotonically](../categorical-distributional-reinforcement-learning/monotone-averaged-projected-iterates.md)
- [Sample-based categorical evaluation and Q-learning with mixture updates](../categorical-distributional-reinforcement-learning/categorical-evaluation-with-mixture-updates.md)
- [Cdf](../cdf.md)

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, Proceedings of the 21st International Conference on Artificial Intelligence and Statistics (AISTATS 2018); numbers from arXiv:1802.08163v1, <https://arxiv.org/abs/1802.08163v1>: appendix Section 9, Lemma 6 and its proof (the proof of Theorem 1).
- J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16 (1994) 185–202, Theorem 2 and Lemmas 5–6, which Rowland and coauthors adapt. <https://www.mit.edu/~jnt/Papers/J052-94-jnt-q.pdf>
