# The distributional Bellman operator contracts the maximal ∞-Wasserstein distance

Let $\mathcal{X}$ and $\mathcal{A}$ be finite nonempty sets of states and actions, $\mathcal{X}$ carrying the $\sigma$-algebra of all its subsets, let $\gamma \in [0, 1)$, let $\mathsf{p}$ be a [reward–transition kernel](reward-and-transition-kernel-mdp.md) that is a [product kernel](../law-eq-prod-iff.md), the reward law $R(x, a)$ not depending on the next state, with [reward moments](../reward-moment.md) $M_q < \infty$ for every $q \ge 1$, and let $\pi$ be a [stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md) with [distributional Bellman operator](distributional-bellman-operator.md) $\mathcal{T}^\pi$. Let $\mathcal{Z}$ be the set of [value distributions](return-distribution-function.md) $Z$ with $\mathbb{E}\bigl[\lvert Z(x, a) \rvert^p\bigr] < \infty$ for every $(x, a)$ and every $p \ge 1$, and let $\bar d_\infty$ be the [maximal $\infty$-Wasserstein distance](maximal-infinity-wasserstein-distance.md). Then $\mathcal{T}^\pi$ maps $\mathcal{Z}$ into $\mathcal{Z}$, and for any two value distributions $Z_1, Z_2 \in \mathcal{Z}$,

$$\bar d_\infty\bigl(\mathcal{T}^\pi Z_1, \mathcal{T}^\pi Z_2\bigr) \le \gamma \, \bar d_\infty(Z_1, Z_2),$$

an inequality in $[0, \infty]$, with $0 \cdot \infty = 0$.

## Remarks

*The source.* Bellemare, Dabney and Munos state: "Lemma 3. $\mathcal{T}^\pi : \mathcal{Z} \to \mathcal{Z}$ is a $\gamma$-contraction in $\bar d_p$." (Section 3.3.1, p. 452; proof in Appendix B of arXiv:1707.06887v1), their $L_p$ norms being defined "for $1 \le p \le \infty$" (Section 3.1, p. 451). Their setting is: "Let $\mathcal{Z}$ denote the space of value distributions with bounded moments" (Section 3.2, p. 451), "We view the reward function as a random vector $R \in \mathcal{Z}$" and "We define the distributional Bellman operator $\mathcal{T}^\pi : \mathcal{Z} \to \mathcal{Z}$ as $\mathcal{T}^\pi Z(x, a) :\overset{D}{=} R(x, a) + \gamma P^\pi Z(x, a)$. (5)" (Section 3.3, p. 451). Dabney, Rowland, Bellemare and Munos use the case $p = \infty$: "since the operator $\mathcal{T}^\pi$ is a $\gamma$-contraction in $\bar d_\infty$" (proof of their Proposition 2, p. 2900).

## Depends on

- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Reward–transition kernel](reward-and-transition-kernel-mdp.md)
- [Reward moment of a reward–transition kernel](../reward-moment.md)
- [Product reward–transition kernels](../law-eq-prod-iff.md)
- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Distributional Bellman operator](distributional-bellman-operator.md)
- [Return-distribution function](return-distribution-function.md)
- [Maximal ∞-Wasserstein distance](maximal-infinity-wasserstein-distance.md)

## Proof depends on

- [Distributional Bellman operator](distributional-bellman-operator.md)
- [Transition operator on value distributions](transition-operator.md)
- [Maximal ∞-Wasserstein distance](maximal-infinity-wasserstein-distance.md)
- [The ∞-Wasserstein distance under an independent shift and a scaling](infinity-wasserstein-under-independent-shift-and-scaling.md)
- [The transition operator does not increase the maximal ∞-Wasserstein distance](transition-operator-infinity-wasserstein-bound.md)

## Sources

- M. G. Bellemare, W. Dabney, R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, pp. 449–458: Sections 3.1–3.3, equation (5) and Lemma 3 (pp. 451–452).
- The same paper as arXiv:1707.06887v1, <https://arxiv.org/abs/1707.06887v1>: Appendix B, the proof of Lemma 3.
- W. Dabney, M. Rowland, M. G. Bellemare, R. Munos, *Distributional Reinforcement Learning With Quantile Regression*, Proceedings of the Thirty-Second AAAI Conference on Artificial Intelligence (AAAI 2018), vol. 32, no. 1, pp. 2892–2901, doi:10.1609/aaai.v32i1.11791: the proof of Proposition 2 (p. 2900).
