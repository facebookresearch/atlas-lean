# Final size jump above a fixed dose resistance

This page concerns the final size of the Kermack–McKendrick epidemic in which every susceptible host has the same dose resistance $m$. It asks how the final size depends on the cumulative force of infection exerted by the initial infectives when that force exceeds the resistance.

**Setting.** In the [Kermack–McKendrick epidemic with dose-threshold resistance](kermack-mckendrick-epidemic-with-dose-threshold-resistance.md), take fixed resistance $\nu = \delta_m$ with $m > 0$. Here the resistance distribution $\nu$ of the susceptible hosts is the point mass $\delta_m$ at $m$, so a host infected at time $r$ turns infective at the time $t$ at which $\int_r^t I(s)\,ds = m$, where $I$ is the force of infection. Let $S(t)$ be the number of susceptible hosts at time $t$, let $J(t) = \int_0^t I(s)\,ds$ be the cumulative force of infection, and let $J_0(t) \le J(t)$ be the cumulative force of infection exerted by the initial infectives. Then $S(t) = S(0)e^{-J(t)}$ and

$$
J(t) = \int_0^t S(0)\, f\bigl([J(t-a) - m]_+\bigr) P(a)\kappa(a)\,da + J_0(t),
$$

where $f(y) = 1 - e^{-y}$, $[r]_+ = \max\{r, 0\}$, $P(a)$ is the probability that an infective host has not died from the disease at infectivity age $a$ (the time since becoming infective), and $\kappa(a)$ is the infective influence of a host of infectivity age $a$. Since $J_0$ and $J$ are increasing, the limits $J_0^\infty = \lim_{t\to\infty} J_0(t)$ and $J^\infty = \lim_{t\to\infty} J(t)$ exist. They are the final cumulative forces of infection due to the initial infectives and due to all infectives. The final number of susceptible hosts is $S^\infty = S(0)e^{-J^\infty}$, and $\mathcal{R}_0 = S(0)\int_0^\infty P(a)\kappa(a)\,da$ is the basic reproduction number of the epidemic without resistance.

**Theorem.** If $J_0^\infty > m$, then $J^\infty$ is the unique solution $z > m$ of $z = \mathcal{R}_0 f(z - m) + J_0^\infty$, and $J^\infty$ is a continuous concave function of $J_0^\infty \in (m,\infty)$ with $J^\infty - J_0^\infty \to \mathcal{R}_0$ as $J_0^\infty \to \infty$. Moreover, if $\mathcal{R}_0 \le 1$, then $J^\infty \to m$ and $S^\infty \to S(0)e^{-m}$ as $J_0^\infty \downarrow m$. If $\mathcal{R}_0 > 1$, let $x > 0$ be the unique positive root of $x = \mathcal{R}_0(1 - e^{-x})$. Then $J^\infty \ge m + x$ and $S^\infty \le S(0)e^{-(m+x)}$ whenever $J_0^\infty > m$, and $J^\infty \to m + x$ as $J_0^\infty \downarrow m$. Equivalently, the $\mathcal{R}_0$ threshold is a threshold $S(0) > S^\sharp = \bigl(\int_0^\infty P\kappa\bigr)^{-1}$ on the initial susceptibles.

## Depends on

- [Kermack–McKendrick epidemic with dose-threshold resistance](kermack-mckendrick-epidemic-with-dose-threshold-resistance.md)
- [Final-size equation of the Kermack–McKendrick model](../../kermack-mckendrick-sir-model/final-size-eq.md)

## Proof depends on

- [Kermack–McKendrick epidemic with dose-threshold resistance](kermack-mckendrick-epidemic-with-dose-threshold-resistance.md)
- [Final-size equation of the Kermack–McKendrick model](../../kermack-mckendrick-sir-model/final-size-eq.md)

## Expansion

Monotone convergence in the integral equation gives $J^\infty = \mathcal{R}_0 f([J^\infty - m]_+) + J_0^\infty$, and $J^\infty$ is the minimal solution, obtained as the limit of the increasing iteration $z_n = \mathcal{R}_0 f([z_{n-1} - m]_+) + J_0^\infty$. When $J_0^\infty > m$, substitute $y = J^\infty - m$, $y_0 = J_0^\infty - m > 0$ to get $y = \mathcal{R}_0 f(y) + y_0$, the classical final-size problem without resistance. Since $f$ is strictly increasing and concave with $f(0) = 0$, $f'(0) = 1$, and $f(y)/y$ is strictly decreasing, the solution is unique and continuous in $y_0$. As $y_0 \downarrow 0$ it tends to $0$ if $\mathcal{R}_0 \le 1$ and to the positive root of $y = \mathcal{R}_0 f(y)$ if $\mathcal{R}_0 > 1$.

## Sources

- Joan Ponce and Horst R. Thieme, "A Kermack–McKendrick type epidemic model with double threshold phenomenon (and a possible application to Covid-19)", Journal of Mathematical Biology 92 (2026), 33, <https://doi.org/10.1007/s00285-026-02348-8>; numbering as in arXiv:2409.17278: Theorem 3.3 (previewed as Theorem 1.2).
