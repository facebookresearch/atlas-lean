# Rejection weight of a drift in the exact-simulation class

Let $\gamma$ be a drift in the class $\mathcal{WF}$ of [drifts for exact rejection sampling of the Wright–Fisher diffusion](exact-simulation-drift-class.md), for the horizon $T > 0$ and starting frequency $x_0 \in [0, 1]$, with $\theta_1, \theta_2 > 0$, the neutral drift $\alpha$, the functions $\tilde\phi$, $\tilde A$ and the constants $\tilde\phi^-$, $\tilde\phi^+$, $\tilde A^+$ as there. Then there is a constant $c > 0$, depending on $\gamma$, $\alpha$, $x_0$, $T$ and the chosen bounds $\tilde\phi^-$ and $\tilde A^+$ but not on the path, such that for $\mathrm{WF}_{\alpha,x_0}$-almost every path $X$

$$\frac{d\mathrm{WF}_{\gamma,x_0}}{d\mathrm{WF}_{\alpha,x_0}}(X) = c\,\exp\bigl\{\tilde A(X_T) - \tilde A^+\bigr\}\,\exp\Bigl\{-\int_0^T \bigl[\tilde\phi(X_t) - \tilde\phi^-\bigr]\,dt\Bigr\},$$

and each of the two exponential factors on the right lies in $(0, 1]$.

## Depends on

- [Drifts for exact rejection sampling of the Wright–Fisher diffusion](exact-simulation-drift-class.md)

## Proof depends on

- [Itô's formula for Itô processes with locally integrable coefficients](../../../../../../Probability/stochastic-calculus/it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md), applied to $\tilde A$

## Sources

- P. A. Jenkins and D. Spanò, Exact simulation of the Wright–Fisher diffusion, Ann. Appl. Probab. 27 (2017), 1478–1509, <https://doi.org/10.1214/16-AAP1236> (not read; unverified); read in arXiv:1506.06998v4, <https://arxiv.org/abs/1506.06998v4>: §5.2, equation (24) and the sentence before it, p. 20; §5.1, the remark after equation (22), p. 19, for the bound by $1$.
