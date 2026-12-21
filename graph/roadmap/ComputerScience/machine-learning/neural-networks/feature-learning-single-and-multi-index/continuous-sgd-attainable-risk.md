# Continuous SGD learnability and attainable dimension-free risk

Fix an integer $P\ge1$ and a function $h:\{-1,1\}^P\to\mathbb R$. The following are equivalent:

1. In the continuous regime, $h$ is strongly $O(d)$-SGD-learnable from one-pass batches on the uniform $d$-dimensional sign cube, with the $P$ target coordinates unknown.
2. For every $\varepsilon>0$ there are an activation $\sigma$ and laws $\mu_a,\mu_w$ satisfying A0 and A2 for some bound $K$, nonnegative penalties $\lambda_a,\lambda_w$ and Lipschitz learning rates $\xi^a,\xi^w:(0,\infty)\to(0,\infty)$ for which the continuous dimension-free dynamics for $h$ have test error satisfying

    $$
    \inf_{t\ge0} R(\rho_t)<\varepsilon.
    $$

The law $\rho_t$ starts with output weight of law $\mu_a$, zero signal weights and radial coordinate $(\int w^2\,d\mu_w(w))^{1/2}$, where $\mu_a$ and $\mu_w$ are the output and scaled input weight laws. The error $R$ is the mean squared prediction error against $h$ on the uniform $P$-dimensional sign cube, without the penalties.

## Depends on

- [Strong SGD learnability with a linear sample budget](strong-sgd-linear-sample-budget.md)
- [Continuous dimension-free dynamics for sparse Boolean targets](boolean-dimension-free-dynamics.md)

## Proof depends on

- [Dimension-free approximation of one-pass batch SGD](boolean-sgd-approximation.md)

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, *The merged-staircase property: a necessary and nearly sufficient condition for SGD learning of sparse functions on two-layer neural networks*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 4782–4887, Definition 4, Section 3, Theorem 6, and Appendix B.2.2. <https://proceedings.mlr.press/v178/abbe22a.html>
