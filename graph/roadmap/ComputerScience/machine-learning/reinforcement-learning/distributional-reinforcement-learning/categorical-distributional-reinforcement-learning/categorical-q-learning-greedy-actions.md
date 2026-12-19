# Greedy actions stabilise in categorical Q-learning

Consider a finite nonempty state set $X$ and a finite nonempty action set $A$, both discrete, with joint reward and next-state law $p(\cdot\mid x,a)$ and discount $0\le\gamma<1$. Write $Q^*(x,a)$ for the optimal action values with the mean rewards and next-state probabilities of $p$. Assume there is a unique optimal policy $\pi^*$: at each $x$ the sole maximiser of $Q^*(x,\cdot)$ is $\pi^*(x)$.

Run the Q-learning variant of [Sample-based categorical evaluation and Q-learning with mixture updates](categorical-evaluation-with-mixture-updates.md) on a fixed equally spaced grid $z_1<\cdots<z_K$ of real numbers, $K\ge 2$, with the sampling and measurability conditions given there. The initial laws are supported in $[z_1,z_K]$. Almost surely the same holds at every step for the target obtained by shifting and discounting the next greedy action's law, before projection. The step sizes $\alpha_t(x,a)$ lie in $[0,1]$, vanish off the sampled pair and satisfy, for a deterministic constant $C$ and almost surely for all $(x,a)$,

$$\sum_{t\ge 0}\alpha_t(x,a)=\infty,\qquad \sum_{t\ge 0}\alpha_t(x,a)^2<C<\infty.$$

For the law $\eta_t^{(x,a)}$ estimated at time $t$, put $Q_t(x,a)=\int z\,\eta_t^{(x,a)}(dz)$. Then almost surely

$$\lim_{t\to\infty}\max_{x\in X,\,a\in A}|Q_t(x,a)-Q^*(x,a)|=0,$$

and there is a finite time after which, at every state $x$, the unique maximiser of $Q_t(x,\cdot)$ is $\pi^*(x)$.

## Depends on

- [Sample-based categorical evaluation and Q-learning with mixture updates](categorical-evaluation-with-mixture-updates.md)
- [Return-distribution function](../return-distributions-and-policy-evaluation/return-distribution-function.md)
- [Categorical projection onto a fixed grid](categorical-projection.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Greedy policies for a return-distribution function](../distributional-control/greedy-policies-for-return-distributions.md)
- [Mean](../mean.md)
- [Reward–transition kernel](../return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md)
- [Mean reward of a reward–transition kernel](../mean-reward.md)
- [Next-state masses of a reward–transition kernel](../transition-prob.md)
- [The next-state masses of a reward–transition kernel form a stochastic MDP](../transition-prob-stochastic.md)
- [Optimal value of a discounted Markov decision process](../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Q-value of an action](../../../../heuristic-search-and-planning/value-iteration/q-value.md)
- [The optimal action value is the unique fixed point of the Q-function optimality operator](../../temporal-difference-learning/return-based-off-policy-learning/optimal-action-value-fixed-point.md)
- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Deterministic policy as a stochastic policy](../../stochastic-policies-and-discounted-occupancy/of-det.md)
- [Stochastic Markov decision process](../../../../heuristic-search-and-planning/value-iteration/stochastic.md)

## Proof depends on

- [The categorical projection preserves the mean on the grid interval](categorical-projection-preserves-the-mean.md)
- [Q-learning converges](../../stochastic-approximation-and-temporal-difference/ae-tendsto-optimal-q.md)
- [Q-function Bellman optimality operator](../../temporal-difference-learning/return-based-off-policy-learning/q-function-bellman-optimality-operator.md)
- [Asynchronous update rule](../../../../not-yet-classified/async-iteration/is-async-iteration.md)
- [Noise contract](../../../../not-yet-classified/noise-averaging/is-centered-noise.md)

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018, PMLR 84, 29–37, [§§2.1–2.3, 3.1–3.3 and 4.3, equation (9) and Theorems 1–2](https://proceedings.mlr.press/v84/rowland18a/rowland18a.pdf) for the setting and [supplement, §8, Algorithm 2, and §9.4, first paragraph of the proof of Theorem 2](https://proceedings.mlr.press/v84/rowland18a/rowland18a-supp.pdf) for convergence of the means and eventual optimal action selection.
- J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16 (1994), 185–202, [§2, Assumptions 1–3 and 5, Theorem 3; §7, equations (26)–(28) and Theorem 4(a)](https://www.mit.edu/~jnt/Papers/J052-94-jnt-q.pdf) for discounted Q-learning with steps chosen before sampling, in cost notation.
- C. J. C. H. Watkins and P. Dayan, *Technical Note: Q-Learning*, Machine Learning 8 (1992), 279–292, [§2, equations (1)–(3) and the theorem on p. 282](https://www.gatsby.ucl.ac.uk/~dayan/papers/cjch.pdf) for the tabular recursion and its bounded-reward convergence theorem with $0<\gamma<1$ and steps strictly below one.
