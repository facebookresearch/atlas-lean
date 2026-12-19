# Sample-based categorical Q-learning converges on a uniform grid

Let $p$ be a joint reward and next-state kernel on finite nonempty discrete state and action sets $X$ and $A$. Let $0\le\gamma<1$. Assume that the discounted process has a unique optimal policy $\pi^*$, so at each state $x$ there is just one action $\pi^*(x)$ maximising the optimal action value for the mean rewards and next-state probabilities of $p$.

Fix $K\ge 2$ equally spaced real points $z_1<\cdots<z_K$. Run the control variant of [Sample-based categorical evaluation and Q-learning with mixture updates](categorical-evaluation-with-mixture-updates.md) with its filtration and conditional sampling rules. Denote the estimated laws at step $t$ by $\eta_t$. Each initial law $\eta_0^{(x,a)}$ is supported in $[z_1,z_K]$. The pair $(x_t,a_t)$ and steps $\alpha_t(x,a)\in[0,1]$ are chosen before drawing the reward $r_t$ and next state $x_{t+1}$. Steps vanish off that pair and, for some deterministic $C$, almost surely for all $(x,a)$,

$$\sum_{t\ge 0}\alpha_t(x,a)=\infty,\qquad \sum_{t\ge 0}\alpha_t(x,a)^2<C<\infty.$$

Let $a_t^*$ maximise the mean of $\eta_t^{(x_{t+1},a)}$ over $a\in A$, with measurable tie breaking. Assume that almost surely at every step the target **before** projection, the image of $\eta_t^{(x_{t+1},a_t^*)}$ under $z\mapsto r_t+\gamma z$, is supported in $[z_1,z_K]$.

Write $\Pi_{\mathcal C}$ for categorical projection onto this grid and $\mathcal T^{\pi^*}$ for the distributional Bellman operator of $\pi^*$. Let $\eta^*_{\mathcal C}$ be the unique fixed point of $\Pi_{\mathcal C}\mathcal T^{\pi^*}$. Then the estimated laws converge almost surely in the supremum Cramér metric:

$$\bar\ell_2(\eta_t,\eta^*_{\mathcal C})\longrightarrow 0\qquad(t\to\infty).$$

Every greedy policy for $\eta^*_{\mathcal C}$ equals $\pi^*$.

## Depends on

- [Greedy actions stabilise in categorical Q-learning](categorical-q-learning-greedy-actions.md)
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
- [Distributional Bellman operator](../return-distributions-and-policy-evaluation/distributional-bellman-operator.md)
- [Cramér distance](cramer-distance.md)
- [The projected categorical operator is a √γ-contraction with a unique fixed point](projected-categorical-operator-fixed-point.md)

## Proof depends on

- [Greedy actions stabilise in categorical Q-learning](categorical-q-learning-greedy-actions.md)
- [Sample-based categorical policy evaluation converges](categorical-policy-evaluation-converges.md)
- [The categorical projection is non-expansive in the Cramér distance](categorical-projection-is-cramer-nonexpansive.md)

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018, PMLR 84, 29–37, [§§2.1–2.3, 3.1–3.3, 4.1, Definition 3, §4.2, Proposition 2, and §4.3, equation (9), Theorem 1(i)–(ii) and Theorem 2](https://proceedings.mlr.press/v84/rowland18a/rowland18a.pdf) for the setting, assumptions and conclusion. The [published supplement, §8, Algorithm 2, and §9.4, proof of Theorem 2](https://proceedings.mlr.press/v84/rowland18a/rowland18a-supp.pdf) gives the mixture update and identifies the limit as the projected fixed point for the optimal policy.
- Separate preprint version: Rowland, Bellemare, Dabney, Munos and Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, [arXiv:1802.08163v1, §4.3.2, Theorem 2, and appendix §9.4](https://arxiv.org/pdf/1802.08163v1).
