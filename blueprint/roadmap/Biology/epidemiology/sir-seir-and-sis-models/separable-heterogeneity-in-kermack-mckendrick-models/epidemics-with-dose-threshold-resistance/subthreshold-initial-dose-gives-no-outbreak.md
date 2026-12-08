# Subthreshold initial dose gives no outbreak

This page concerns the Kermack–McKendrick epidemic in which every susceptible host has the same dose resistance $m$. It asks what happens when the cumulative force of infection exerted by the initial infectives never exceeds that resistance.

**Setting.** In the [Kermack–McKendrick epidemic with dose-threshold resistance](kermack-mckendrick-epidemic-with-dose-threshold-resistance.md), take fixed resistance $\nu = \delta_m$ with $m > 0$. Here the resistance distribution $\nu$ of the susceptible hosts is the point mass $\delta_m$ at $m$, so a host infected at time $r$ turns infective at the time $t$ at which $\int_r^t I(s)\,ds = m$, where $I$ is the force of infection. Let $S(t)$ be the number of susceptible hosts at time $t$, let $J(t) = \int_0^t I(s)\,ds$ be the cumulative force of infection, and let $J_0(t) \le J(t)$ be the cumulative force of infection exerted by the initial infectives. Then $S(t) = S(0)e^{-J(t)}$ and

$$
J(t) = \int_0^t S(0)\, f\bigl([J(t-a) - m]_+\bigr) P(a)\kappa(a)\,da + J_0(t),
$$

where $f(y) = 1 - e^{-y}$, $[r]_+ = \max\{r, 0\}$, $P(a)$ is the probability that an infective host has not died from the disease at infectivity age $a$ (the time since becoming infective), and $\kappa(a)$ is the infective influence of a host of infectivity age $a$. Since $J_0$ is increasing, the limit $J_0^\infty = \lim_{t\to\infty} J_0(t) \in [0,\infty]$ exists. It is the final cumulative force of infection due to the initial infectives. We write $J = J_0$ when $J(t) = J_0(t)$ for all $t \ge 0$.

**Theorem.** If $J_0^\infty \le m$, then $J = J_0$ and $S(t) \ge S(0)e^{-m}$ for all $t$: no newly infected host ever becomes infective.

## Depends on

- [Kermack–McKendrick epidemic with dose-threshold resistance](kermack-mckendrick-epidemic-with-dose-threshold-resistance.md)

## Proof depends on

- [Kermack–McKendrick epidemic with dose-threshold resistance](kermack-mckendrick-epidemic-with-dose-threshold-resistance.md)

## Expansion

Monotone convergence in the integral equation gives $J^\infty = \mathcal{R}_0 f([J^\infty - m]_+) + J_0^\infty$ for $J^\infty = \lim_{t\to\infty} J(t)$ and $\mathcal{R}_0 = S(0)\int_0^\infty P(a)\kappa(a)\,da$. Here $J^\infty$ is the minimal solution, obtained as the limit of the increasing iteration $z_n = \mathcal{R}_0 f([z_{n-1} - m]_+) + J_0^\infty$. If $J_0^\infty \le m$ the iteration never leaves $[0,m]$, where $f([\cdot - m]_+) = 0$.

## Sources

- Joan Ponce and Horst R. Thieme, "A Kermack–McKendrick type epidemic model with double threshold phenomenon (and a possible application to Covid-19)", Journal of Mathematical Biology 92 (2026), 33, <https://doi.org/10.1007/s00285-026-02348-8>; numbering as in arXiv:2409.17278: Theorem 3.2 (previewed as Theorem 1.1).
