# Hawk–Dove Hölder exponent preservation

This page concerns the multilevel replicator dynamics of the Hawk–Dove game, in which individuals compete within groups and groups compete by their average payoff. It asks how the thinness of the distribution of groups near full cooperation, measured by a Hölder exponent, evolves in time.

**Model.** Groups play a symmetric two-strategy game with payoffs $R$ (C vs C), $S$ (C vs D), $T$ (D vs C), $P$ (D vs D). In a group with cooperator fraction $x$, set

$$\alpha = R - S - T + P, \quad \beta = S - P, \quad \gamma = S + T - 2P, \qquad \pi_C(x) - \pi_D(x) = \beta + \alpha x, \quad G(x) = P + \gamma x + \alpha x^2,$$

where $\pi_C(x)$ and $\pi_D(x)$ are the average payoffs of a cooperator and of a defector in the group, and $G$ is the average payoff of the group. In the limit of infinitely many infinitely large groups (nested Moran processes, within-group selection strength $w_I$, between-group strength $w_G$ and timescale $\Lambda$), the density $f(t,x)$ of group compositions solves the *two-level replicator equation*

$$\partial_t f = -\partial_x\big[x(1-x)(\beta + \alpha x)\,f\big] + \lambda f\Big[G(x) - \int_0^1 G(y)f(t,y)\,dy\Big], \qquad \lambda = \frac{w_G\Lambda}{w_I}.$$

**Measure-valued solutions.** A measure-valued solution is a family $\mu_t$ of probability measures on $[0,1]$ (the distribution of group compositions at time $t$) such that, for every $C^1$ test function $\psi$,

$$\frac{d}{dt}\int_0^1 \psi(x)\,\mu_t(dx) = \int_0^1 \Big\{\psi'(x)\,x(1-x)(\beta+\alpha x) + \lambda\,\psi(x)\Big[G(x) - \int_0^1 G(y)\,\mu_t(dy)\Big]\Big\}\,\mu_t(dx).$$

**Hölder exponent.** A measure $\mu$ has *Hölder exponent* $\theta$ near $x=1$ if $\mu([1-y,1])/y^{\Theta}$ tends to $0$ as $y \to 0$ for every $\Theta<\theta$ and to $\infty$ for every $\Theta>\theta$. So the tail behaves like $\mu([1-y,1]) \sim y^\theta$. For example, $\mu(dx) = \theta(1-x)^{\theta-1}\,dx$ has Hölder exponent $\theta$ near $x=1$.

**Hawk–Dove ($\alpha<0<\beta<|\alpha|$).** Within groups the cooperator fraction is pushed to the interior equilibrium $\beta/|\alpha|$. The Prisoner's Dilemma ($T>R>P>S$) case is the separate page [Prisoner's Dilemma Hölder exponent preservation](prisoner-s-dilemma-h-lder-exponent-preservation.md).

**Proposition.** For measure-valued solutions $\mu_t$, the Hölder exponent $\theta$ of $\mu_t$ near $x = 1$ (the tail $\mu_t([1-y,1]) \sim y^\theta$) is preserved in time for the Prisoner's Dilemma and Hawk–Dove games. The case stated here is the Hawk–Dove game: if $\mu_0$ has Hölder exponent $\theta$ near $x=1$, then $\mu_t$ has Hölder exponent $\theta$ near $x=1$ for every $t>0$.

## Expansion

Along characteristics of the within-group flow $\dot x = x(1-x)(\beta + \alpha x)$, with flow map $\phi_s$, the equation becomes a linear transport equation with a nonlocal growth term. So $\mu_t$ is the push-forward of $\mu_0$ reweighted by $\exp\big(\lambda\int_0^t G(\phi_s(x))\,ds\big)$ and renormalized. Near $x=1$ the within-group flow drains mass away from full cooperation at an exponential rate, while the group-selection weight amplifies the mass that remains there.

## Sources

- Daniel B. Cooney, "Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social Dilemmas", arXiv:1910.06020 (2019), Proposition 3.2, <https://doi.org/10.48550/arXiv.1910.06020>.
