# Anderson's reverse-time stochastic differential equation

The time reversal $\bar{X}_s = X_{T - s}$ of an Itô diffusion $dX_t = f(X_t, t)\,dt + g(t)\,dW_t$ solves the reverse-time SDE with drift $-f(x, T-s) + g(T-s)^2 \nabla \log p_{T-s}(x)$.

Let $d \ge 1$ and $T > 0$, and let $(X_t)_{t \in [0, T]}$ solve the forward Itô stochastic differential equation on $\mathbb{R}^d$

$$
dX_t = f(X_t, t)\, dt + g(t)\, dW_t, \qquad X_0 \sim p_0,
$$

where $W_t$ is a standard $d$-dimensional Brownian motion, $g : [0, T] \to (0, \infty)$ is continuous, and the drift $f$ and marginal densities $p_t(x)$ satisfy the global regularity and integrability hypotheses of Anderson (1982) and Haussmann–Pardoux (1986) (in particular $p_t > 0$ is smooth on $(0, T] \times \mathbb{R}^d$ and $\int_0^T \mathbb{E}[\|\nabla \log p_t(X_t)\|_2^2]\, dt < \infty$).

Then the time-reversed process $\bar{X}_s = X_{T - s}$ ($s \in [0, T]$) solves the **reverse-time Itô SDE**

$$
d\bar{X}_s = \Bigl[-f(\bar{X}_s, T - s) + g(T - s)^2 \, \nabla \log p_{T - s}(\bar{X}_s)\Bigr] ds + g(T - s)\, d\bar{W}_s, \qquad \bar{X}_0 \sim p_T,
$$

where $(\bar{W}_s)_{s \in [0, T]}$ is a standard Brownian motion with respect to the reverse filtration.

In particular, for the forward Ornstein–Uhlenbeck process $f(x, t) = -x$, $g(t) = \sqrt{2}$, the reverse-time SDE is

$$
d\bar{X}_s = \bigl(\bar{X}_s + 2 \nabla \log p_{T - s}(\bar{X}_s)\bigr)\, ds + \sqrt{2}\, d\bar{W}_s.
$$

## Depends on

- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)

## Proof depends on

- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)

## Expansion

A complete expansion formalizes the reverse-time martingale characterization of Anderson (1982) and Haussmann–Pardoux (1986):

1. **Forward Fokker–Planck equation.** Verify $\partial_t p_t = -\nabla \cdot (p_t f) + \frac{1}{2} g^2 \Delta p_t$ in the weak sense.
2. **Reverse-time generator via integration by parts.** For smooth test functions $\varphi, \psi \in C_c^\infty(\mathbb{R}^d)$ and $0 < s < t < T$, compute $\frac{d}{ds} \mathbb{E}[\varphi(X_s) \psi(X_t)]$ using the forward Kolmogorov equation and integrate by parts against $p_s$ to identify the backward drift $-f + g^2 \nabla \log p_s$.
3. **Martingale problem identification.** Deduce that $\bar{X}_s$ solves the weak reverse-time SDE driven by a reverse Brownian motion $\bar{W}_s$.

## Background

- [Score and optimal denoiser for Gaussian data](../score-matching-and-tweedie/gaussian-data-score-and-denoiser.md): Gaussian score special case

## Sources

- B. D. O. Anderson, *Reverse-time diffusion equation models*, Stochastic Processes and their Applications 12(3) (1982), 313–326, Section 2. <https://doi.org/10.1016/0304-4149(82)90051-5>
- U. G. Haussmann and E. Pardoux, *Time reversal of diffusions*, The Annals of Probability 14(4) (1986), 1188–1205, Theorem 2.1. <https://doi.org/10.1214/aop/1176992362>
