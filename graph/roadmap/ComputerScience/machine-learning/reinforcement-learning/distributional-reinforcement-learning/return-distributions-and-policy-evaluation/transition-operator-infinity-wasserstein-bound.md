# The transition operator does not increase the maximal ∞-Wasserstein distance

Let $\mathcal{X}$ and $\mathcal{A}$ be finite nonempty sets of states and actions, $\mathcal{X}$ carrying the $\sigma$-algebra of all its subsets, let $P(x' \mid x, a)$ be the [transition probabilities](../transition-prob.md) of a [reward–transition kernel](reward-and-transition-kernel-mdp.md), let $\pi$ be a [stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md) with [transition operator](transition-operator.md) $P^\pi$, and let $d_\infty$ and $\bar d_\infty$ be the $\infty$-Wasserstein distance and the [maximal $\infty$-Wasserstein distance](maximal-infinity-wasserstein-distance.md). Then for any two [value distributions](return-distribution-function.md) $Z_1$ and $Z_2$ and every $(x, a) \in \mathcal{X} \times \mathcal{A}$,

$$d_\infty\bigl(P^\pi Z_1(x, a), P^\pi Z_2(x, a)\bigr) \le \bar d_\infty(Z_1, Z_2),$$

an inequality in $[0, \infty]$.

## Remarks

*The source.* In their proof of Lemma 3, Bellemare, Dabney and Munos write: "By the properties of $d_p$, we have $d_p(\mathcal{T}^\pi Z_1(x, a), \mathcal{T}^\pi Z_2(x, a)) = d_p(R(x, a) + \gamma P^\pi Z_1(x, a), R(x, a) + \gamma P^\pi Z_2(x, a)) \le \gamma d_p(P^\pi Z_1(x, a), P^\pi Z_2(x, a)) \le \gamma \sup_{x', a'} d_p(Z_1(x', a'), Z_2(x', a'))$, where the last line follows from the definition of $P^\pi$ (see (4))." (arXiv:1707.06887v1, Appendix B, p. 12), their $L_p$ norms being defined "for $1 \le p \le \infty$" (Section 3.1, p. 451).

## Depends on

- [Reward–transition kernel](reward-and-transition-kernel-mdp.md)
- [Next-state masses of a reward–transition kernel](../transition-prob.md)
- [Stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Transition operator on value distributions](transition-operator.md)
- [Maximal ∞-Wasserstein distance](maximal-infinity-wasserstein-distance.md)
- [Return-distribution function](return-distribution-function.md)

## Proof depends on

- [Transition operator on value distributions](transition-operator.md)
- [Maximal ∞-Wasserstein distance](maximal-infinity-wasserstein-distance.md)

## Sources

- M. G. Bellemare, W. Dabney, R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, pp. 449–458: Section 3.1 (p. 451) and Lemma 3 (p. 452), whose proof is in the paper's appendix.
- The same paper as arXiv:1707.06887v1, <https://arxiv.org/abs/1707.06887v1>: Appendix B, the proof of Lemma 3 (p. 12).
