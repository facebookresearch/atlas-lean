# Overdamped Kramers escape rate

For an overdamped Brownian reaction coordinate with friction $\gamma > 0$ diffusing in a smooth one-dimensional potential $U$ at temperature $T > 0$, the steady-state escape rate from a unique well minimum $x_a$ over a unique barrier maximum $x_b$ satisfies the Kramers high-barrier asymptotic formula proportional to $\sqrt{U''(x_a)|U''(x_b)|}/(2\pi\gamma)$ times the Boltzmann factor.

**Setting.** Let $U \in C^3(\mathbb{R})$ have points $x_a < x_b < x_c$ such that $U$ is nonincreasing on $(-\infty, x_a]$ with $\lim_{x \to -\infty} U(x) = +\infty$, $x_a$ is the unique global minimizer of $U$ on $(-\infty, x_c]$ with $U''(x_a) > 0$, $x_b$ is the unique global maximizer of $U$ on $[x_a, x_c]$ with $U''(x_b) < 0$, $U(x_c) < U(x_b)$, and $\int_{-\infty}^{x_c} e^{-\beta U(x)}\,dx < \infty$ for all sufficiently large $\beta = (k_B T)^{-1} > 0$. Set barrier height $\Delta U = U(x_b) - U(x_a) > 0$, friction $\gamma > 0$, and diffusivity $D = (\beta\gamma)^{-1}$. Let $P(x)$ be the steady Smoluchowski density on $(-\infty, x_c]$ normalized by $\int_{-\infty}^{x_c} P(x)\,dx = 1$ with a reflecting boundary at $-\infty$, absorbing boundary $P(x_c) = 0$, and point reinjection at the well minimum $x_a$ (so the steady flux is $0$ on $(-\infty, x_a)$ and constant $J = k_{\mathrm{flux}}(\beta)$ on $(x_a, x_c)$, equaling the reciprocal mean first-passage time $1 / \tau_{\mathrm{MFPT}}(x_a \to x_c)$), which satisfies

$$k_{\mathrm{flux}}(\beta) = D \left(\int_{x_a}^{x_c} e^{\beta U(y)} \int_{-\infty}^{y} e^{-\beta U(x)}\, dx\, dy\right)^{-1}.$$

**Theorem (Overdamped Kramers formula).** As $\beta \to +\infty$ with $U$ and $\gamma$ fixed,

$$k_{\mathrm{flux}}(\beta) \sim \frac{\sqrt{U''(x_a)\,|U''(x_b)|}}{2\pi \gamma} \exp\!\left(-\frac{U(x_b) - U(x_a)}{k_B T}\right),$$

meaning the ratio of the left-hand side to the right-hand side converges to $1$ as $\beta \to +\infty$.

## Depends on

- [Overdamped Smoluchowski equation in a periodic potential](../brownian-ratchets-and-molecular-motors/overdamped-smoluchowski-equation-in-periodic-potential.md)

## Proof depends on

- [Overdamped Smoluchowski equation in a periodic potential](../brownian-ratchets-and-molecular-motors/overdamped-smoluchowski-equation-in-periodic-potential.md)
- [Smoluchowski first-passage integral with a reflecting wall](reflecting-wall-first-passage-integral.md)
- [Population over flux for a Smoluchowski point source](point-source-population-over-flux.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Taylor's theorem with the Lagrange remainder](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Gaussian integral](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Einstein relation for Brownian motion](../../../Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/einstein-relation-for-brownian-motion.md): the diffusivity convention with mobility $1/\gamma$.

## Expansion

1. Justify the limit as the reflecting wall tends to $-\infty$. Identify the limiting solution $t$ of the backward equation with the mean first-passage time to $x_c$ and verify $\lim_{x\to-\infty}P(x)t'(x)=0$ for the point source at $x_a$.
2. Establish the two-variable Laplace asymptotic at $(x_a,x_b)$, including control of the unbounded tail under the stated integrability hypothesis:

    $$
    \int_{x_a}^{x_c} e^{\beta U(y)}\int_{-\infty}^{y} e^{-\beta U(x)}\,dx\,dy
    \sim \frac{2\pi e^{\beta\Delta U}}{\beta\sqrt{U''(x_a)|U''(x_b)|}}.
    $$

## Sources

- H. A. Kramers, "Brownian motion in a field of force and the diffusion model of chemical reactions", *Physica* 7(4) (1940), 284–304, Sec. 2. <https://doi.org/10.1016/S0031-8914(40)90098-2>
- P. Hänggi, P. Talkner, and M. Borkovec, "Reaction-rate theory: fifty years after Kramers", *Reviews of Modern Physics* 62(2) (1990), 251–341, Sec. IV.A (overdamped Kramers rate). <https://doi.org/10.1103/RevModPhys.62.251>
