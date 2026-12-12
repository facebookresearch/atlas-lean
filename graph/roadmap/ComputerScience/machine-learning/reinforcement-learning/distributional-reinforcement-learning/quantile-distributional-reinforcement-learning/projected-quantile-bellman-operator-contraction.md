# The quantile-projected distributional Bellman operator contracts the maximal ∞-Wasserstein distance

Let $\mathcal{X}$ and $\mathcal{A}$ be finite nonempty sets of states and actions, $\mathcal{X}$ carrying the $\sigma$-algebra of all its subsets, let $\gamma \in [0, 1)$, let $\mathsf{p}$ be a [reward–transition kernel](../return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md) that is a [product kernel](../law-eq-prod-iff.md), the reward law $R(x, a)$ not depending on the next state, with [reward moments](../reward-moment.md) $M_q < \infty$ for every $q \ge 1$, and let $\pi$ be a [stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md) with [distributional Bellman operator](../return-distributions-and-policy-evaluation/distributional-bellman-operator.md) $\mathcal{T}^\pi$. Let $\mathcal{Z}$ be the set of [value distributions](../return-distributions-and-policy-evaluation/return-distribution-function.md) $Z$ with $\mathbb{E}\bigl[\lvert Z(x, a) \rvert^p\bigr] < \infty$ for every $(x, a)$ and every $p \ge 1$, let $\Pi_{W_1}$ be the [quantile projection](quantile-projection.md) with $N$ quantiles, applied to each $Z(x, a)$, and let $\bar d_\infty$ be the [maximal $\infty$-Wasserstein distance](../return-distributions-and-policy-evaluation/maximal-infinity-wasserstein-distance.md). Then for any two value distributions $Z_1, Z_2 \in \mathcal{Z}$,

$$\bar d_\infty\bigl(\Pi_{W_1} \mathcal{T}^\pi Z_1, \Pi_{W_1} \mathcal{T}^\pi Z_2\bigr) \le \gamma \, \bar d_\infty(Z_1, Z_2),$$

an inequality in $[0, \infty]$, with $0 \cdot \infty = 0$.

## Remarks

*The source.* Dabney, Rowland, Bellemare and Munos state: "Proposition 2. Let $\Pi_{W_1}$ be the quantile projection defined as above, and when applied to value distributions gives the projection for each state-value distribution. For any two value distributions $Z_1, Z_2 \in \mathcal{Z}$ for an MDP with countable state and action spaces, $\bar d_\infty(\Pi_{W_1} \mathcal{T}^\pi Z_1, \Pi_{W_1} \mathcal{T}^\pi Z_2) \le \gamma \bar d_\infty(Z_1, Z_2)$. (11)" (p. 2896; proof in the appendix, pp. 2900–2901). Their space of value distributions is "$\mathcal{Z} = \{Z : \mathcal{X} \times \mathcal{A} \to \mathscr{P}(\mathbb{R}) \mid \mathbb{E}[|Z(x, a)|^p] < \infty, \forall (x, a), p \ge 1\}$" and their metric is "the maximal form of the Wasserstein metric introduced by (Bellemare, Dabney, and Munos 2017), $\bar d_p(Z_1, Z_2) := \sup_{x, a} W_p(Z_1(x, a), Z_2(x, a))$. (6)" (p. 2894).

*The reward and the operator.* Bellemare, Dabney and Munos write: "Let $\mathcal{Z}$ denote the space of value distributions with bounded moments", "We view the reward function as a random vector $R \in \mathcal{Z}$" and "We define the distributional Bellman operator $\mathcal{T}^\pi : \mathcal{Z} \to \mathcal{Z}$ as $\mathcal{T}^\pi Z(x, a) :\overset{D}{=} R(x, a) + \gamma P^\pi Z(x, a)$. (5)" (p. 451).

## Depends on

- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Reward–transition kernel](../return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md)
- [Reward moment of a reward–transition kernel](../reward-moment.md)
- [Product reward–transition kernels](../law-eq-prod-iff.md)
- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Distributional Bellman operator](../return-distributions-and-policy-evaluation/distributional-bellman-operator.md)
- [Return-distribution function](../return-distributions-and-policy-evaluation/return-distribution-function.md)
- [Maximal ∞-Wasserstein distance](../return-distributions-and-policy-evaluation/maximal-infinity-wasserstein-distance.md)
- [Quantile projection](quantile-projection.md)

## Proof depends on

- [Distributional Bellman operator](../return-distributions-and-policy-evaluation/distributional-bellman-operator.md)
- [The distributional Bellman operator contracts the maximal ∞-Wasserstein distance](../return-distributions-and-policy-evaluation/distributional-bellman-operator-infinity-contraction.md)
- [Maximal ∞-Wasserstein distance](../return-distributions-and-policy-evaluation/maximal-infinity-wasserstein-distance.md)
- [The ∞-Wasserstein distance is the largest gap between the quantile functions](../return-distributions-and-policy-evaluation/infinity-wasserstein-distance-as-largest-quantile-gap.md)
- [Quantile projection](quantile-projection.md)
- [The ∞-Wasserstein distance between two quantile projections](infinity-wasserstein-distance-between-quantile-projections.md)
- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Sources

- W. Dabney, M. Rowland, M. G. Bellemare, R. Munos, *Distributional Reinforcement Learning With Quantile Regression*, Proceedings of the Thirty-Second AAAI Conference on Artificial Intelligence (AAAI 2018), vol. 32, no. 1, pp. 2892–2901, doi:10.1609/aaai.v32i1.11791: Proposition 2 (p. 2896) and its proof (pp. 2900–2901).
- M. G. Bellemare, W. Dabney, R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, pp. 449–458: Sections 3.2–3.3, equation (5) (p. 451).
