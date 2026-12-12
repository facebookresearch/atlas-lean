# Maximal ∞-Wasserstein distance

For probability distributions $F$ and $G$ on $\mathbb{R}$ let

$$d_\infty(F, G) = \inf_{(U, V)} \operatorname*{ess\,sup} \lvert U - V \rvert \in [0, \infty],$$

the infimum over all pairs $(U, V)$ of real [random variables](../../../../../Probability/foundations/probability-measures/probability-measure-map.md) on a common [probability space](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) with respective distributions $F$ and $G$, where the [essential supremum](../../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md) is taken with respect to that probability. Let $\mathcal{X}$ and $\mathcal{A}$ be finite nonempty sets of states and actions. For two [value distributions](return-distribution-function.md) $Z_1$ and $Z_2$, which assign probability distributions $Z_1(x, a)$ and $Z_2(x, a)$ on $\mathbb{R}$ to every state–action pair, the maximal $\infty$-Wasserstein distance is

$$\bar d_\infty(Z_1, Z_2) = \max_{(x, a) \in \mathcal{X} \times \mathcal{A}} d_\infty\bigl(Z_1(x, a), Z_2(x, a)\bigr) \in [0, \infty].$$

## Expansion

Statement prerequisites:

- [Essential supremum of a function](../../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Return-distribution function](return-distribution-function.md)

## Sources

- M. G. Bellemare, W. Dabney, R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, pp. 449–458: Sections 3.1–3.2 (p. 451).
- The same paper as arXiv:1707.06887v1, <https://arxiv.org/abs/1707.06887v1>, Section 3.1 (p. 3), which writes the essential supremum in $\|U\|_\infty$ where the proceedings print a supremum.
