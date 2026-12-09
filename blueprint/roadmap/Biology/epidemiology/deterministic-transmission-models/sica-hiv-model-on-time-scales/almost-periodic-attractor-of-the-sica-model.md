# Almost periodic attractor of the SICA model

This page is about the long-time behaviour of the SICA model of HIV/AIDS transmission on an arbitrary time scale with an almost periodic contact function. It asks whether the model has an almost periodic solution, whether that solution is unique, and whether it attracts the other solutions.

**Model.** Let $\mathbb T^+$ be a time scale (a nonempty closed subset of $(0,\infty)$), with delta derivative $x^\Delta$ and forward jump $x^\sigma(t) = x(\sigma(t))$, where $\sigma(t) = \inf\{\tau\in\mathbb T^+ : \tau > t\}$, and with graininess $\mu(t) = \sigma(t) - t$; for $\mathbb T = \mathbb R$ these are $x'$ and $x$, for $\mathbb T = h\mathbb Z$ they are a forward difference quotient and $x(t+h)$. The SICA dynamics of susceptibles $x_1$, untreated HIV-infected $x_2$, chronically infected under treatment $x_3$ and AIDS cases $x_4$ is

$$x_1^\Delta = \Lambda - \beta\lambda(t)x_1^\sigma - \nu x_1^\sigma, \qquad x_2^\Delta = \beta\lambda(t)x_1 - (\rho + \phi + \nu)x_2^\sigma + \gamma x_4 + \omega x_3,$$

$$x_3^\Delta = \phi x_2 - (\omega + \nu)x_3^\sigma, \qquad x_4^\Delta = \rho x_2 - (\gamma + \nu + d)x_4^\sigma,$$

with recruitment $\Lambda$, transmission rate $\beta$, natural death $\nu$, treatment rate $\phi$, treatment default rates $\rho$ (from $I = x_2$) and $\omega$ (from $C = x_3$), AIDS treatment rate $\gamma$ and AIDS death rate $d$, all positive. The contact function $\lambda(t)$ is the effective contact rate with HIV-infected people, which the model describes as $\frac{\beta}{N}(x_2 + \eta_Cx_3 + \eta_Ax_4)$ with $0\le\eta_C\le1$, $\eta_A\ge1$, where $N = x_1 + x_2 + x_3 + x_4$ is the total population. On this page, as in $(H_1)$, $\lambda$ enters the system as a given function of $t$; it is not recomputed from the state of each solution.

**Hypotheses.** $(H_1)$: $\lambda$ is almost periodic with $0 < \lambda^L\le\lambda(t)\le\lambda^U$, where $\lambda^L$ and $\lambda^U$ are the infimum and the supremum of $\lambda$ on $\mathbb T^+$.

Let $m, M$ be permanence bounds, meaning constants $0 < m\le M$ such that every positive solution satisfies $m\le x_i(t)\le M$, $i = 1,\dots,4$, for all sufficiently large $t$. Such constants exist under $(H_1)$ by the permanence result for this model.

$(H_2)$: with these $m, M$,

$$\Gamma_2 := \max\Big\{\beta\lambda^U + \tfrac{\beta^2M}{2m},\ \rho + \phi,\ \omega + \tfrac{\beta^2M}{2m}\eta_C,\ \gamma + \tfrac{\beta^2M}{2m}\eta_A\Big\} < \Gamma_1 := \min\{\beta\lambda^L + \nu,\ \rho + \phi + \nu,\ \omega + \nu,\ \gamma + \nu + d\},$$

with $\Gamma_1,\Gamma_2$ positively regressive on $\mathbb T$. This condition means $1 + \mu(t)\Gamma_j > 0$ for all $t$ and $j = 1, 2$.

A solution $x$ is almost periodic when, on an almost periodic time scale, for every $\varepsilon > 0$ the set of shifts $\tau$ with $|x(t+\tau) - x(t)| < \varepsilon$ for all $t$ is relatively dense. It is uniformly asymptotically stable when solutions that start close to it stay close, uniformly in the initial time, and converge to it.

**Theorem.** Under $(H_1)$ and $(H_2)$, the system has a unique almost periodic solution with values in $\{m\le x_i\le M\}$, and it is uniformly asymptotically stable.

The source places the almost periodic solution in the invariant set $\{m\le x_i\le M,\ N\le\Lambda/\nu\}$. That set fails to be invariant on $\mathbb T = h\mathbb Z$. On $\mathbb Z$ with $\Lambda=\beta=1$, $\nu=0.1$, $\rho=\phi=\omega=\gamma=d=0.01$, $\eta_C=\eta_A=1$, $\lambda\equiv0.1$ and $x(t_0)=(8.9,1,0.05,0.05)$, the starting population is $N=10=\Lambda/\nu$, and one step gives $N=10.046$. The page therefore drops the constraint $N\le\Lambda/\nu$.

On $\mathbb T = \mathbb R$ this gives a globally attracting almost periodic HIV/AIDS regime for seasonally or irregularly forced transmission; on $\mathbb T = \mathbb Z$ it gives the same conclusion for the discrete-time model.

## Expansion

For the almost periodic solution one uses the time-scale version of a Lyapunov criterion: if a function $V(t,x,z)$ comparable to $\|x - z\|$, Lipschitz in its state arguments, decays along pairs of solutions in the product system, and a bounded solution exists, then there is a unique uniformly asymptotically stable almost periodic solution. For a Lyapunov function measuring the distance between two solutions, the decay rate is at least $\Gamma_1 - \Gamma_2$, where $\Gamma_1$ collects the outflow rates and $\Gamma_2$ bounds the cross-coupling terms, which is why $(H_2)$ is needed.

## Sources

- Zahra Belarbi, Benaoumeur Bayour, Delfim F. M. Torres, "Uniform stability of dynamic SICA HIV transmission models on time scales", arXiv (2024). Theorem 4.1 (Section 4). <https://doi.org/10.48550/arXiv.2406.18596>. Published version: Applicationes Mathematicae 51(2) (2024), 163–177, <https://doi.org/10.4064/am2521-6-2024>; locators above refer to the arXiv version.
