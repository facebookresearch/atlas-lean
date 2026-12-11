# Gaussian linearized random-feature model

For Gaussian covariates $x_i \sim \mathcal{N}(0, I_d)$, spherical weights $\theta_j \sim \mathrm{Unif}(\mathbb{S}^{d-1}(\sqrt{d}))$, and linear targets, the Gaussian linearized feature model replaces $\sigma(\langle \theta_j, x \rangle / \sqrt{d})$ by $\mu_0 + \mu_1 \langle \theta_j, x \rangle / \sqrt{d} + \mu_* w_j$, yielding the same proportional-limit prediction risk.

Let $X \in \mathbb{R}^{n \times d}$ have i.i.d. rows $x_i \sim \mathcal{N}(0, I_d)$ and let $\Theta \in \mathbb{R}^{N \times d}$ have independent i.i.d. rows $\theta_j \sim \mathrm{Unif}(\mathbb{S}^{d-1}(\sqrt{d}))$ (Mei–Montanari Section 7, Gaussian covariates with linear target $f_d(x) = \langle \beta_{d, 1}, x \rangle$). Given an activation $\sigma$ with nonzero parameters $0 < |\mu_0|, |\mu_1|, |\mu_*| < \infty$ and an independent matrix $W \in \mathbb{R}^{n \times N}$ with i.i.d. $\mathcal{N}(0, 1)$ entries, the **noisy linear feature matrix** is

$$
Z^{\mathrm{lin}} = \mu_0 \mathbf{1}_n \mathbf{1}_N^\top + \frac{\mu_1}{\sqrt{d}} X \Theta^\top + \mu_* W \in \mathbb{R}^{n \times N},
$$

with test feature vector $u_j(x) = \mu_0 + \frac{\mu_1}{\sqrt{d}} \langle \theta_j, x \rangle + \mu_* w_j$ for an independent $w \sim \mathcal{N}(0, I_N)$. Mei–Montanari Theorem 7 establishes that in this setting, the proportional-limit prediction risk of ridge regression on $Z^{\mathrm{lin}}$ coincides with the limiting prediction risk of the nonlinear random-features model.

## Depends on

- [Random-features ridge regression model in the proportional regime](random-features-ridge-model.md)
- [Gaussian Hermite activation parameters for random features](hermite-activation-decomposition-parameters.md)

## Proof depends on

- [Gaussian Hermite activation parameters for random features](hermite-activation-decomposition-parameters.md)

## Sources

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Section 7, Theorem 7. <https://doi.org/10.1002/cpa.22008>
- S. Goldt, B. Loureiro, G. Reeves, F. Krzakala, M. Mézard, and L. Zdeborová, *The Gaussian equivalence of generative models for learning with shallow neural networks*, Proceedings of Mathematical and Scientific Machine Learning (MSML 2021), PMLR 145 (2022), 426–471. <https://proceedings.mlr.press/v145/goldt22a.html>
