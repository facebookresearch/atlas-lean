# Stochastic nutrient–plankton model is well posed

This page concerns the stochastic nutrient–phytoplankton–zooplankton chain with environmental white noise. It asks whether the chain has solutions for all time that stay in the nonnegative orthant, and what kind of process these solutions form.

**Model.** Let $X, Y, Z \ge 0$ be the densities of a limiting nutrient, phytoplankton and herbivorous zooplankton, driven by independent standard Brownian motions $W_1, W_2, W_3$:

$$dX = \big[\Lambda - F_1(X,Y)XY - \alpha_1 X + \alpha_4 Y + \alpha_5 Z\big]dt + \sigma_1 X\,dW_1,$$

$$dY = \big[F_1(X,Y)XY - F_2(Y,Z)YZ - \alpha_2 Y\big]dt + \sigma_2 Y\,dW_2,$$

$$dZ = \big[F_2(Y,Z)YZ - \alpha_3 Z\big]dt + \sigma_3 Z\,dW_3.$$

Here $\Lambda > 0$ is the nutrient input, $\alpha_1$ the nutrient washout, $\alpha_2, \alpha_3$ the loss rates of the plankton, $\alpha_4 < \alpha_2$, $\alpha_5 < \alpha_3$ the recycling rates, and $\sigma_1, \sigma_2, \sigma_3$ the coefficients of the white-noise terms on the three densities. The functional responses $F_1, F_2$ are functions on $\mathbb{R}_+^2$ bounded by $L > 0$, $F_1(u,v)u$ and $F_2(u,v)u$ are Lipschitz with constant at most $L$, and $u \mapsto F_1(u,0)u$ is nondecreasing. We write $\mathbb{R}_+^3 = \{(x,y,z) : x, y, z \ge 0\}$ for the closed nonnegative orthant, and $t \ge 0$ for time.

**Theorem.** For every initial value in $\mathbb{R}_+^3$ there is a unique global solution that stays in $\mathbb{R}_+^3$, with $X(t) > 0$ for $t > 0$, and it is a Feller–Markov process.

## Sources

- Alexandru Hening, Nguyen Trong Hieu, Dang Hai Nguyen and Nhu Ngoc Nguyen, "Stochastic nutrient-plankton models", *Journal of Differential Equations* 376 (2023), 370–405, <https://doi.org/10.1016/j.jde.2023.08.017>. Preprint version: arXiv:2303.07534 (2023), Theorem 1.1 (Section 1), <https://doi.org/10.48550/arXiv.2303.07534>.
