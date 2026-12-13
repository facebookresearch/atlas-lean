# Distributional Bellman operator

The distributional Bellman operator of a policy $\pi$ maps each return-distribution function $\eta$ to the return-distribution function $\mathcal{T}^\pi \eta$ defined below.

Let $\mathsf{p}$ be a [reward–transition kernel](../return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md) with a finite nonempty set of states $\mathcal{X}$, carrying the $\sigma$-algebra of all its subsets, and a finite nonempty set of actions $\mathcal{A}$, $\gamma \in [0,1)$ and $\pi$ a [stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md). For $r \in \mathbb{R}$ let $f_{r,\gamma}(t) = r + \gamma t$, and for a probability measure $\nu$ on $\mathbb{R}$ let $(f_{r,\gamma})_\# \nu$ be its pushforward, $(f_{r,\gamma})_\# \nu(B) = \nu(f_{r,\gamma}^{-1}(B))$. The operator $\mathcal{T}^\pi : \mathscr{P}(\mathbb{R})^{\mathcal{X} \times \mathcal{A}} \to \mathscr{P}(\mathbb{R})^{\mathcal{X} \times \mathcal{A}}$ on [return-distribution functions](../return-distributions-and-policy-evaluation/return-distribution-function.md) is

$$(\mathcal{T}^\pi \eta)^{(x,a)}(B) = \sum_{(x',a') \in \mathcal{X} \times \mathcal{A}} \pi(a' \mid x') \int_{\mathbb{R}} (f_{r,\gamma})_\# \eta^{(x',a')}(B) \, \mathsf{p}(dr, x' \mid x,a)$$

for Borel sets $B \subseteq \mathbb{R}$, with $\mathsf{p}(\cdot, x' \mid x,a)$ the [reward measures](../reward-measure.md).

## Expansion

Statement prerequisites:

- [Reward–transition kernel](../return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md)
- [Return-distribution function](../return-distributions-and-policy-evaluation/return-distribution-function.md)
- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Convolution of probability measures](../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/conv.md)
- [Reward measure of a reward–transition kernel at a next state](../reward-measure.md)
- [Next-state masses of a reward–transition kernel](../transition-prob.md)
- [Conditional reward law of a reward–transition kernel](../cond-reward-law.md)
- [Product reward–transition kernels](../law-eq-prod-iff.md)
- [Reward moment of a reward–transition kernel](../reward-moment.md)
- [Has Finite Moment](../has-finite-moment.md)

Proof prerequisites:

- [Reward–transition kernel](../return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md)
- [Return-distribution function](../return-distributions-and-policy-evaluation/return-distribution-function.md)
- [The next-state masses of a reward–transition kernel form a stochastic MDP](../transition-prob-stochastic.md)
- [Conditional reward laws of a reward–transition kernel as normalized slices](../cond-reward-law-eq-smul.md)

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017); numbers from arXiv:1707.06887v1, <https://arxiv.org/abs/1707.06887v1>: Section 3.3, eqs. (4)–(5) and the independence assumption after them.
- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, Proceedings of the 21st International Conference on Artificial Intelligence and Statistics (AISTATS 2018); numbers from arXiv:1802.08163v1, <https://arxiv.org/abs/1802.08163v1>: Section 2.3, Definition 1 (pushforward measures) and eq. (3).
- J. Gerstenberg, R. Neininger and D. Spiegel, *On solutions of the distributional Bellman equation*, Electronic Research Archive 31(8) (2023) 4459–4483, <https://doi.org/10.3934/era.2023228>; numbers from the published version, which agree with arXiv:2202.00081v3 (not read; unverified): Section 1.2, eq. (1.5) (not read; unverified), and Remark 3 (checked once; unverified) with the encoding of Example 2 (not read; unverified).
