# A projection onto one quantile after a transition does not increase the maximal ∞-Wasserstein distance between Dirac value distributions

Let $\mathcal{X}$ and $\mathcal{A}$ be finite nonempty sets of states and actions, $\mathcal{X}$ carrying the $\sigma$-algebra of all its subsets, let $P(x' \mid x, a)$ be the [transition probabilities](../transition-prob.md) of a [reward–transition kernel](../return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md), let $\pi$ be a [stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md) with [transition operator](../return-distributions-and-policy-evaluation/transition-operator.md) $P^\pi$, and let $\bar d_\infty$ be the [maximal $\infty$-Wasserstein distance](../return-distributions-and-policy-evaluation/maximal-infinity-wasserstein-distance.md). For $\tau \in (0, 1)$ let $\Pi_\tau$ map a [probability distribution](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) $\nu$ on $\mathbb{R}$ to the Dirac mass $\delta_{F_\nu^{-1}(\tau)}$ at its $\tau$-quantile, $F_\nu^{-1}$ being its [inverse cumulative distribution function](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md), and apply it to each $Z(x, a)$ of a [value distribution](../return-distributions-and-policy-evaluation/return-distribution-function.md) $Z$. Let $Z$ and $Y$ be value distributions such that every $Z(x, a)$ and every $Y(x, a)$ is a single Dirac mass. Then

$$\bar d_\infty(\Pi_\tau P^\pi Z, \Pi_\tau P^\pi Y) \le \bar d_\infty(Z, Y).$$

## Remarks

*The source.* Dabney, Rowland, Bellemare and Munos state: "Lemma 3. Consider an MDP with countable state and action spaces. Let $Z, Y$ be value distributions such that each state-action distribution $Z(x, a)$, $Y(x, a)$ is given by a single Dirac. Consider the particular case where rewards are identically 0 and $\gamma = 1$, and let $\tau \in [0, 1]$. Denote by $\Pi_\tau$ the projection operator that maps a probability distribution onto a Dirac delta located at its $\tau^{th}$ quantile. Then $\bar d_\infty(\Pi_\tau \mathcal{T}^\pi Z, \Pi_\tau \mathcal{T}^\pi Y) \le \bar d_\infty(Z, Y)$" (supporting results of the appendix, p. 2901). Their operator is that of Bellemare, Dabney and Munos, "$\mathcal{T}^\pi Z(x, a) :\overset{D}{=} R(x, a) + \gamma P^\pi Z(x, a)$. (5)" (p. 451).

## Depends on

- [Reward–transition kernel](../return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md)
- [Next-state masses of a reward–transition kernel](../transition-prob.md)
- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Transition operator on value distributions](../return-distributions-and-policy-evaluation/transition-operator.md)
- [Maximal ∞-Wasserstein distance](../return-distributions-and-policy-evaluation/maximal-infinity-wasserstein-distance.md)
- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Return-distribution function](../return-distributions-and-policy-evaluation/return-distribution-function.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Transition operator on value distributions](../return-distributions-and-policy-evaluation/transition-operator.md)
- [Maximal ∞-Wasserstein distance](../return-distributions-and-policy-evaluation/maximal-infinity-wasserstein-distance.md)
- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Sources

- W. Dabney, M. Rowland, M. G. Bellemare, R. Munos, *Distributional Reinforcement Learning With Quantile Regression*, Proceedings of the Thirty-Second AAAI Conference on Artificial Intelligence (AAAI 2018), vol. 32, no. 1, pp. 2892–2901, doi:10.1609/aaai.v32i1.11791: appendix, supporting results, Lemma 3 and its proof (p. 2901).
- M. G. Bellemare, W. Dabney, R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, pp. 449–458: Section 3.3, equations (4) and (5) (p. 451).
