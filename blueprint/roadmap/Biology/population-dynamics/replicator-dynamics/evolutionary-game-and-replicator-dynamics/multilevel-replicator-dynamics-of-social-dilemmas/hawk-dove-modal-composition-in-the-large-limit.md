# Hawk–Dove modal composition in the large-λ limit

This page concerns the steady densities of the Hawk–Dove multilevel replicator dynamics. It asks where the most abundant group composition at steady state lies when between-group competition becomes much stronger than within-group competition, and how it compares with the composition that maximizes group payoff.

**Model.** Groups play a symmetric two-strategy game with payoffs $R$ (C vs C), $S$ (C vs D), $T$ (D vs C), $P$ (D vs D). In a group with cooperator fraction $x$, set

$$\alpha = R - S - T + P, \quad \beta = S - P, \quad \gamma = S + T - 2P, \qquad \pi_C(x) - \pi_D(x) = \beta + \alpha x, \quad G(x) = P + \gamma x + \alpha x^2,$$

where $\pi_C(x)$ and $\pi_D(x)$ are the average payoffs of a cooperator and of a defector in the group, and $G$ is the average payoff of the group. In the limit of infinitely many infinitely large groups (nested Moran processes, within-group selection strength $w_I$, between-group strength $w_G$ and timescale $\Lambda$), the density $f(t,x)$ of group compositions solves the *two-level replicator equation*

$$\partial_t f = -\partial_x\big[x(1-x)(\beta + \alpha x)\,f\big] + \lambda f\Big[G(x) - \int_0^1 G(y)f(t,y)\,dy\Big], \qquad \lambda = \frac{w_G\Lambda}{w_I}.$$

**Hawk–Dove ($\alpha<0<\beta<|\alpha|$).** Within groups the cooperator fraction is pushed to the interior equilibrium $\beta/|\alpha|$.

**Hölder exponent.** A density $f$ has *Hölder exponent* $\theta$ near $x=1$ if $\int_{1-y}^1 f(z)\,dz\,/\,y^{\Theta}$ tends to $0$ as $y \to 0$ for every $\Theta<\theta$ and to $\infty$ for every $\Theta>\theta$, so the tail behaves like $y^\theta$.

**Steady densities.** Above the threshold $\lambda\big(\gamma - (\beta + |\alpha|)\big) > |\alpha|\,\theta$, steady densities $f^\lambda_\theta$ exist. They are time-independent solutions of the two-level replicator equation with Hölder exponent $\theta$ near $x=1$, with $f^\lambda_\theta(x) = 0$ for $x \le \beta/|\alpha|$ and, for $\beta/|\alpha| < x \le 1$,

$$f^\lambda_\theta(x) = Z^{-1}\, x^{\beta^{-1}[\lambda(|\alpha| - \gamma) + (|\alpha| - \beta)\theta] - 1}\,(1-x)^{\theta - 1}\,(|\alpha| x - \beta)^{\beta^{-1}[\lambda(\gamma - |\alpha| - \beta) - |\alpha|\theta] - 1},$$

where $Z$ makes the total mass $1$. The *modal composition* $\hat x_\lambda$ of $f^\lambda_\theta$ is the composition $x$ at which $f^\lambda_\theta(x)$ is largest. The group-optimal composition $x^*$ is the maximizer of $G$ on $[0,1]$.

**Proposition.** For the Hawk–Dove steady densities $f^\lambda_\theta$: for $\theta\ge1$, as $\lambda\to\infty$ their modal composition tends to $\gamma/|\alpha| - 1 \in (0,1)$ if $\gamma < 2|\alpha|$, which is strictly below the group-optimal composition $x^* = \gamma/(2|\alpha|)$ (a shadow of within-group selection), and tends to $1$ if $\gamma > 2|\alpha|$.

## Expansion

Steady states are found by solving the stationary first-order ODE explicitly.

## Sources

- Daniel B. Cooney, "Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social Dilemmas", arXiv:1910.06020 (2019), Proposition 5.2, <https://doi.org/10.48550/arXiv.1910.06020>.
