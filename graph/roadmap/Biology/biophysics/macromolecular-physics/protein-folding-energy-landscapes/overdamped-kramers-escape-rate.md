# Overdamped Kramers escape rate

For an overdamped Brownian reaction coordinate with friction $\gamma > 0$ diffusing in a smooth one-dimensional potential $U$ at temperature $T > 0$, the steady-state escape rate from a unique well minimum $x_a$ over a unique barrier maximum $x_b$ satisfies the Kramers high-barrier asymptotic formula proportional to $\sqrt{U''(x_a)|U''(x_b)|}/(2\pi\gamma)$ times the Boltzmann factor.

**Setting.** Let $U \in C^3(\mathbb{R})$ have points $x_a < x_b < x_c$ such that $U$ is nonincreasing on $(-\infty, x_a]$ with $\lim_{x \to -\infty} U(x) = +\infty$, $x_a$ is the unique global minimizer of $U$ on $(-\infty, x_c]$ with $U''(x_a) > 0$, $x_b$ is the unique global maximizer of $U$ on $[x_a, x_c]$ with $U''(x_b) < 0$, $U(x_c) < U(x_b)$, and $\int_{-\infty}^{x_c} e^{-\beta U(x)}\,dx < \infty$ for all sufficiently large $\beta = (k_B T)^{-1} > 0$. Set barrier height $\Delta U = U(x_b) - U(x_a) > 0$, friction $\gamma > 0$, and diffusivity $D = (\beta\gamma)^{-1}$. Let $P(x)$ be the steady Smoluchowski density on $(-\infty, x_c]$ normalized by $\int_{-\infty}^{x_c} P(x)\,dx = 1$ with a reflecting boundary at $-\infty$, absorbing boundary $P(x_c) = 0$, and point reinjection at the well minimum $x_a$ (so the steady flux is $0$ on $(-\infty, x_a)$ and constant $J = k_{\mathrm{flux}}(\beta)$ on $(x_a, x_c)$, equaling the reciprocal mean first-passage time $1 / \tau_{\mathrm{MFPT}}(x_a \to x_c)$), which satisfies

$$k_{\mathrm{flux}}(\beta) = D \left(\int_{x_a}^{x_c} e^{\beta U(y)} \int_{-\infty}^{y} e^{-\beta U(x)}\, dx\, dy\right)^{-1}.$$

**Theorem (Overdamped Kramers formula).** As $\beta \to +\infty$ with $U$ and $\gamma$ fixed,

$$k_{\mathrm{flux}}(\beta) \sim \frac{\sqrt{U''(x_a)\,|U''(x_b)|}}{2\pi \gamma} \exp\!\left(-\frac{U(x_b) - U(x_a)}{k_B T}\right),$$

meaning the ratio of the left-hand side to the right-hand side converges to $1$ as $\beta \to +\infty$.

## Depends on

- [Overdamped Smoluchowski equation in a periodic potential](../../diffusion-and-molecular-motors/brownian-ratchets-and-molecular-motors/overdamped-smoluchowski-equation-in-periodic-potential.md)

## Proof depends on

- [Overdamped Smoluchowski equation in a periodic potential](../../diffusion-and-molecular-motors/brownian-ratchets-and-molecular-motors/overdamped-smoluchowski-equation-in-periodic-potential.md)

## Expansion

Decompose into three self-contained lemmas:

1. Exact one-dimensional flux-over-population / mean-first-passage integral identity for the steady Smoluchowski equation on $(-\infty, x_c]$ with reflecting boundary at $-\infty$, absorbing boundary $P(x_c) = 0$, point reinjection at $x_a$, and unit total population:

$$k_{\mathrm{flux}}(\beta) = D \left(\int_{x_a}^{x_c} e^{\beta U(y)} \int_{-\infty}^{y} e^{-\beta U(x)}\, dx\, dy\right)^{-1}.$$

2. Two-variable Laplace asymptotic expansion of the nested integral over $\{(x, y) : x \le y,\ x_a \le y \le x_c\}$ around the unique global maximizer $(x_a, x_b)$ of $U(y) - U(x)$: because $x_a$ is the unique global minimizer of $U$ on $(-\infty, x_c]$, $x_b$ is the unique global maximizer of $U$ on $[x_a, x_c]$, and $U(x) \to +\infty$ as $x \to -\infty$, one has $U(y) - U(x) \le \Delta U$ with equality uniquely at $(x_a, x_b)$ and a uniform gap away from $(x_a, x_b)$, yielding $e^{\beta\Delta U} \cdot 2\pi / (\beta \sqrt{U''(x_a)|U''(x_b)|})$.
3. Cancellation of $\beta$ via the Einstein relation $D = (\beta\gamma)^{-1}$ to obtain the Kramers prefactor $\sqrt{U''(x_a)|U''(x_b)|} / (2\pi\gamma)$.

## Sources

- H. A. Kramers, "Brownian motion in a field of force and the diffusion model of chemical reactions", *Physica* 7(4) (1940), 284–304, Sec. 2. <https://doi.org/10.1016/S0031-8914(40)90098-2>
- P. Hänggi, P. Talkner, and M. Borkovec, "Reaction-rate theory: fifty years after Kramers", *Reviews of Modern Physics* 62(2) (1990), 251–341, Sec. IV.A (overdamped Kramers rate). <https://doi.org/10.1103/RevModPhys.62.251>
