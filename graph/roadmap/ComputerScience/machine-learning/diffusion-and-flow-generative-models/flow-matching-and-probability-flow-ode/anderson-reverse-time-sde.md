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
- [Brownian motion in the enlarged backward filtration](brownian-motion-in-the-backward-filtration.md): the driving noise on the unit interval under (H1) and (H2).

## Expansion

1. Prove the weak forward Fokker–Planck equation for drift $f$ and scalar diffusion coefficient $g$ on $[0,T]$.
2. Identify the reverse generator from the two-time expectations of smooth compactly supported tests under explicit hypotheses on $f$, $g$ and $p_t$.
3. Relate the backward Brownian motion to the weak reverse SDE on $[0,T]$ with the stated score drift and reverse filtration, including the Ornstein–Uhlenbeck case.

## Background

- [Diffusion hypotheses and backward filtration for time reversal](pardoux-diffusion-hypotheses.md)
- [Weighted density estimate along the diffusion columns](weighted-density-estimate-for-time-reversal.md)
- [Directional zero-set locality for weak diffusion densities](directional-zero-set-locality-for-weak-diffusion-densities.md)
- [Weighted square integral of a diffusion transition expectation](weighted-transition-estimate-for-time-reversal.md)
- [A Brownian increment tested against a later diffusion value](brownian-increment-against-a-diffusion-observable.md)
- [Score and optimal denoiser for Gaussian data](../gaussian-data-score-and-denoiser.md): Gaussian score special case

## Sources

- B. D. O. Anderson, *Reverse-time diffusion equation models*, Stochastic Processes and their Applications 12(3) (1982), 313–326, Section 2 (not read; unverified). <https://doi.org/10.1016/0304-4149(82)90051-5>
- U. G. Haussmann and E. Pardoux, *Time reversal of diffusions*, The Annals of Probability 14(4) (1986), 1188–1205, Theorem 2.1 (not read; unverified). <https://doi.org/10.1214/aop/1176992362>
