# Sample-based categorical policy evaluation converges

Sample-based categorical policy evaluation with mixture updates converges almost surely to the fixed point of the projected categorical operator, in the supremum Cramér metric. Then the stochastic iterates track the deterministic categorical fixed point.

Fix a grid $z_1 < z_2 < \dots < z_K$ with $K \ge 2$. Run the [categorical evaluation algorithm](../categorical-distributional-reinforcement-learning/categorical-evaluation-with-mixture-updates.md) (evaluation variant) for a policy $\pi$ with $\gamma \in [0,1)$, initial laws supported in $[z_1, z_K]$, and step sizes $\alpha_t(x,a) \in [0,1]$ satisfying the Robbins–Monro conditions, with the sampling and measurability conditions stated there. Then, with $\eta_{\mathcal{C}}$ the [fixed point of the projected categorical operator](../categorical-distributional-reinforcement-learning/projected-categorical-operator-fixed-point.md) and $\bar \ell_2$ the [supremum Cramér metric](../categorical-distributional-reinforcement-learning/cramer-distance.md),

$$\bar \ell_2(\eta_t, \eta_{\mathcal{C}}) \to 0 \quad \text{as } t \to \infty, \text{ almost surely.}$$

## Depends on

- [Sample-based categorical evaluation and Q-learning with mixture updates](../categorical-distributional-reinforcement-learning/categorical-evaluation-with-mixture-updates.md)
- [The projected categorical operator is a √γ-contraction with a unique fixed point](../categorical-distributional-reinforcement-learning/projected-categorical-operator-fixed-point.md)
- [Cramér distance](../categorical-distributional-reinforcement-learning/cramer-distance.md)

## Proof depends on

- [Averaged projected iterates from the grid endpoints converge monotonically](../categorical-distributional-reinforcement-learning/monotone-averaged-projected-iterates.md)
- [Tightening one sandwich when the accumulated noise vanishes](evaluation-bounds/tightening-step.md)
- [Conditional centering of the projected categorical target](sampled-categorical-target-is-unbiased.md)
- [Noise averaging and restart bounds for finitely many coordinates](../../../../not-yet-classified/noise-averaging/ae-tendsto-zero-and-uniform-tail-fintype.md)
- [Cramér distance](../categorical-distributional-reinforcement-learning/cramer-distance.md)
- [Cdf](../cdf.md)

## Expansion

Rowland and coauthors use [the endpoint comparison](evaluation-bounds/README.md) in §9.1 of the supplement to pass from the monotone endpoint bounds to convergence in the supremum Cramér metric. The theorem concerns the mixture update, not the Kullback–Leibler gradient update of C51.

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, Proceedings of the 21st International Conference on Artificial Intelligence and Statistics (AISTATS 2018); numbers from arXiv:1802.08163v1, <https://arxiv.org/abs/1802.08163v1>: Section 4.3, Theorem 1, proved in appendix Section 9.
