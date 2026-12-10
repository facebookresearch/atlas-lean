# Both plankton die out when lambda_1 < 0

This page concerns the stochastic nutrient–phytoplankton–zooplankton chain. It asks what happens to the two plankton species when the invasion rate $\lambda_1$ of rare phytoplankton into the nutrient-only stochastic equilibrium is negative.

**Model.** Let $X, Y, Z \ge 0$ be the densities of a limiting nutrient, phytoplankton and herbivorous zooplankton, driven by independent standard Brownian motions $W_1, W_2, W_3$:

$$dX = \big[\Lambda - F_1(X,Y)XY - \alpha_1 X + \alpha_4 Y + \alpha_5 Z\big]dt + \sigma_1 X\,dW_1,$$

$$dY = \big[F_1(X,Y)XY - F_2(Y,Z)YZ - \alpha_2 Y\big]dt + \sigma_2 Y\,dW_2,$$

$$dZ = \big[F_2(Y,Z)YZ - \alpha_3 Z\big]dt + \sigma_3 Z\,dW_3.$$

Here $\Lambda > 0$ is the nutrient input, $\alpha_1$ the nutrient washout, $\alpha_2, \alpha_3$ the loss rates of the plankton, $\alpha_4 < \alpha_2$, $\alpha_5 < \alpha_3$ the recycling rates, and $\sigma_1, \sigma_2, \sigma_3$ the intensities of the environmental noise on the three densities. The functional responses $F_1, F_2$ are functions on $\mathbb{R}_+^2$ bounded by $L > 0$, $F_1(u,v)u$ and $F_2(u,v)u$ are Lipschitz with constant at most $L$, and $u \mapsto F_1(u,0)u$ is nondecreasing.

**Invasion rate of phytoplankton.** The nutrient-only process $d\hat X = (\Lambda - \alpha_1\hat X)dt + \sigma_1\hat X\,dW_1$ has a unique invariant law $\mu_1$, an inverse Gamma distribution. Define

$$\lambda_1 = \int_{[0,\infty)} F_1(u,0)\,u\,\mu_1(du) - \alpha_2 - \frac{\sigma_2^2}{2}.$$

**Theorem.** For initial values in $(0,\infty)^3$, if $\lambda_1 < 0$, then almost surely $\frac{\ln Y(t)}{t} \to \lambda_1$ and $\frac{\ln Z(t)}{t} \to -\alpha_3 - \frac{\sigma_3^2}{2}$ (both plankton die out).

## Sources

- Alexandru Hening, Nguyen Trong Hieu, Dang Hai Nguyen and Nhu Ngoc Nguyen, "Stochastic nutrient-plankton models", *Journal of Differential Equations* 376 (2023), 370–405, <https://doi.org/10.1016/j.jde.2023.08.017>. Preprint version: arXiv:2303.07534 (2023), Theorem 1.2 (Section 1), <https://doi.org/10.48550/arXiv.2303.07534>.
