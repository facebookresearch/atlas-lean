# Hawk–Dove delta convergence below the threshold

This page concerns the Hawk–Dove case of the multilevel replicator dynamics, in which individuals compete within groups and groups compete by their average payoff. It asks when between-group competition is too weak to shift the long-time distribution of groups away from the within-group equilibrium.

**Model.** Groups play a symmetric two-strategy game with payoffs $R$ (C vs C), $S$ (C vs D), $T$ (D vs C), $P$ (D vs D). In a group with cooperator fraction $x$, set

$$\alpha = R - S - T + P, \quad \beta = S - P, \quad \gamma = S + T - 2P, \qquad \pi_C(x) - \pi_D(x) = \beta + \alpha x, \quad G(x) = P + \gamma x + \alpha x^2,$$

where $\pi_C(x)$ and $\pi_D(x)$ are the average payoffs of a cooperator and of a defector in the group, and $G$ is the average payoff of the group. In the limit of infinitely many infinitely large groups (nested Moran processes, within-group selection strength $w_I$, between-group strength $w_G$ and timescale $\Lambda$), the density $f(t,x)$ of group compositions solves the *two-level replicator equation*

$$\partial_t f = -\partial_x\big[x(1-x)(\beta + \alpha x)\,f\big] + \lambda f\Big[G(x) - \int_0^1 G(y)f(t,y)\,dy\Big], \qquad \lambda = \frac{w_G\Lambda}{w_I}.$$

**Measure-valued solutions.** A measure-valued solution is a family $\mu_t$ of probability measures on $[0,1]$ (the distribution of group compositions at time $t$) such that, for every $C^1$ test function $\psi$,

$$\frac{d}{dt}\int_0^1 \psi(x)\,\mu_t(dx) = \int_0^1 \Big\{\psi'(x)\,x(1-x)(\beta+\alpha x) + \lambda\,\psi(x)\Big[G(x) - \int_0^1 G(y)\,\mu_t(dy)\Big]\Big\}\,\mu_t(dx).$$

Here $\mu_t \rightharpoonup \nu$ means weak convergence of measures as $t \to \infty$, and $\delta_a$ is the point mass at $a$.

**Hölder exponents.** A measure $\mu$ has *Hölder exponent* $\theta$ near $x=1$ if $\mu([1-y,1])/y^{\Theta}$ tends to $0$ as $y \to 0$ for every $\Theta<\theta$ and to $\infty$ for every $\Theta>\theta$, so the tail behaves like $\mu([1-y,1]) \sim y^\theta$. The Hölder exponent $\zeta$ near $x=0$ is defined in the same way with $\mu([0,y])$ in place of $\mu([1-y,1])$.

**Hawk–Dove ($\alpha<0<\beta<|\alpha|$).** Within groups the cooperator fraction is pushed to the interior equilibrium $\beta/|\alpha|$.

**Proposition.** In the Hawk–Dove game, if the initial measure $\mu_0$ has Hölder exponents $\zeta>0$ near $0$ and $\theta$ near $1$ and $\lambda\big(\gamma - (\beta + |\alpha|)\big) < |\alpha|\,\theta$, then $\mu_t \rightharpoonup \delta_{\beta/|\alpha|}$: group selection is too weak to move groups away from the within-group optimum for defectors.

## Expansion

Along characteristics of the within-group flow $\dot x = x(1-x)(\beta + \alpha x)$, with flow map $\phi_s$, the equation becomes a linear transport equation with a nonlocal growth term. So $\mu_t$ is the push-forward of $\mu_0$ reweighted by $\exp\big(\lambda\int_0^t G(\phi_s(x))\,ds\big)$ and renormalized. Near $x=1$ the within-group flow drains mass away from full cooperation at an exponential rate, while the group-selection weight amplifies the mass that remains there. Since the tail exponent $\theta$ is preserved, comparing these two exponential rates decides whether mass near $x=1$ survives, which gives the threshold, as in the Prisoner's Dilemma case.

## Sources

- Daniel B. Cooney, "Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social Dilemmas", arXiv:1910.06020 (2019), Proposition 5.1, <https://doi.org/10.48550/arXiv.1910.06020>.
