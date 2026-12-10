# Transition operator on value distributions

Let $\mathcal{X}$ and $\mathcal{A}$ be finite nonempty sets of states and actions, $\mathcal{X}$ carrying the $\sigma$-algebra of all its subsets, let $P(x' \mid x, a)$ be the [transition probabilities](../transition-prob.md) of a [reward–transition kernel](reward-and-transition-kernel-mdp.md), and let $\pi$ be a [stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md). The transition operator $P^\pi$ maps a [value distribution](return-distribution-function.md) $Z$, which assigns a probability distribution $Z(x, a)$ on $\mathbb{R}$ to every state–action pair, to the value distribution whose components are the [mixtures](../mixture.md)

$$P^\pi Z(x, a) = \sum_{x' \in \mathcal{X}} \sum_{a' \in \mathcal{A}} P(x' \mid x, a) \, \pi(a' \mid x') \, Z(x', a'),$$

the [law](../../../../../Probability/foundations/probability-measures/probability-measure-map.md) of a draw from $Z(X', A')$ with $X' \sim P(\cdot \mid x, a)$ and $A' \sim \pi(\cdot \mid X')$.

## Remarks

*The source.* Bellemare, Dabney and Munos write: "We view the reward function as a random vector $R \in \mathcal{Z}$, and define the transition operator $P^\pi : \mathcal{Z} \to \mathcal{Z}$, $P^\pi Z(x, a) :\overset{D}{=} Z(X', A')$, $X' \sim P(\cdot \mid x, a)$, $A' \sim \pi(\cdot \mid X')$, (4) where we use capital letters to emphasize the random nature of the next state-action pair $(X', A')$." (Section 3.3, p. 451).

## Depends on

- [Reward–transition kernel](reward-and-transition-kernel-mdp.md)
- [Next-state masses of a reward–transition kernel](../transition-prob.md)
- [The next-state masses of a reward–transition kernel form a stochastic MDP](../transition-prob-stochastic.md)
- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Return-distribution function](return-distribution-function.md)
- [Mixture of probability measures](../mixture.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)

## Proof depends on

None.

## Sources

- M. G. Bellemare, W. Dabney, R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, pp. 449–458: Section 3.3, equation (4) (p. 451).
