# Coexistence when lambda_1 > 0 and lambda_2 > 0

This page concerns the long-run behaviour of the stochastic nutrient–phytoplankton–zooplankton chain when both invasion rates $\lambda_1$ and $\lambda_2$ are positive. It asks about the invariant laws of the chain on the open orthant and about how its transition laws approach them.

**Model.** Let $X, Y, Z \ge 0$ be the densities of a limiting nutrient, phytoplankton and herbivorous zooplankton, driven by independent standard Brownian motions $W_1, W_2, W_3$:

$$dX = \big[\Lambda - F_1(X,Y)XY - \alpha_1 X + \alpha_4 Y + \alpha_5 Z\big]dt + \sigma_1 X\,dW_1,$$

$$dY = \big[F_1(X,Y)XY - F_2(Y,Z)YZ - \alpha_2 Y\big]dt + \sigma_2 Y\,dW_2,$$

$$dZ = \big[F_2(Y,Z)YZ - \alpha_3 Z\big]dt + \sigma_3 Z\,dW_3.$$

Here $\Lambda > 0$ is the nutrient input, $\alpha_1$ the nutrient washout, $\alpha_2, \alpha_3$ the loss rates of the plankton, $\alpha_4 < \alpha_2$, $\alpha_5 < \alpha_3$ the recycling rates, and $\sigma_1, \sigma_2, \sigma_3$ the intensities of the environmental noise on the three densities. The functional responses $F_1, F_2$ are functions on $\mathbb{R}_+^2$ bounded by $L > 0$, $F_1(u,v)u$ and $F_2(u,v)u$ are Lipschitz with constant at most $L$, and $u \mapsto F_1(u,0)u$ is nondecreasing. We write $\mathbb{R}_+^3 = \{(x,y,z) : x, y, z \ge 0\}$, and for an initial value $\mathbf{s} = (x,y,z) \in \mathbb{R}_+^3$ we write $\mathbb{P}_{\mathbf{s}}$ and $\mathbb{E}_{\mathbf{s}}$ for probability and expectation of the solution started at $\mathbf{s}$.

**Invasion rates.** The nutrient-only process $d\hat X = (\Lambda - \alpha_1\hat X)dt + \sigma_1\hat X\,dW_1$ has a unique invariant law $\mu_1$, an inverse Gamma distribution. Define

$$\lambda_1 = \int_{[0,\infty)} F_1(u,0)\,u\,\mu_1(du) - \alpha_2 - \frac{\sigma_2^2}{2}.$$

If $\lambda_1 > 0$ the nutrient–phytoplankton subsystem, that is the model with $Z \equiv 0$, has a unique invariant law $\mu_{12}$ on $(0,\infty)^2$, and

$$\lambda_2 = \int_{(0,\infty)^2} F_2(y,0)\,y\,\mu_{12}(dx\,dy) - \alpha_3 - \frac{\sigma_3^2}{2},$$

the per-capita growth rate of rare zooplankton averaged over $\mu_{12}$.

**Moment exponent and convergence.** Let $q_0 > 1$ be an exponent for which the solution has uniformly bounded moments: there are constants $\alpha_0 > 0$ and $C > 0$ such that, for every $q \in [1, q_0]$, every $t \ge 0$ and every $\mathbf{s} = (x,y,z) \in \mathbb{R}_+^3$,

$$\mathbb{E}_{\mathbf{s}}\big(1 + X(t) + Y(t) + Z(t)\big)^q \le (1 + x + y + z)^q e^{-\alpha_0 t} + C.$$

Let $P_t(\mathbf{s}, \cdot) = \mathbb{P}_{\mathbf{s}}\big((X(t),Y(t),Z(t)) \in \cdot\big)$ be the transition probability of the process, and let $\|\cdot\|_{TV}$ be the total variation distance between probability measures.

**Theorem.** For initial values $\mathbf{s} \in (0,\infty)^3$: if $\lambda_1 > 0$ and $\lambda_2 > 0$, there is a unique invariant probability measure $\mu^\circ$ on $(0,\infty)^3$ and, for the exponent $q_0 > 1$ above and all $1 \le \tilde q < q_0$,

$$\lim_{t\to\infty} t^{\tilde q - 1}\,\big\|P_t(\mathbf{s}, \cdot) - \mu^\circ\big\|_{TV} = 0.$$

## Sources

- Alexandru Hening, Nguyen Trong Hieu, Dang Hai Nguyen and Nhu Ngoc Nguyen, "Stochastic nutrient-plankton models", *Journal of Differential Equations* 376 (2023), 370–405, <https://doi.org/10.1016/j.jde.2023.08.017>. Preprint version: arXiv:2303.07534 (2023), Theorem 1.4 (Section 1), <https://doi.org/10.48550/arXiv.2303.07534>.
