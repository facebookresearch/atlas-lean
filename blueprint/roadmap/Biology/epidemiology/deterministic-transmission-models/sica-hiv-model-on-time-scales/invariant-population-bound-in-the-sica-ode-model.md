# Invariant population bound in the SICA ODE model

This page is about the total population of the SICA model of HIV/AIDS transmission in continuous time. It asks whether a population that starts at or below the level $\Lambda/\nu$, set by recruitment and natural death, can later exceed that level.

**Model.** Let $\mathbb T^+$ be a time scale (a nonempty closed subset of $(0,\infty)$), with delta derivative $x^\Delta$ and forward jump $x^\sigma(t) = x(\sigma(t))$, where $\sigma(t) = \inf\{\tau\in\mathbb T^+ : \tau > t\}$; for $\mathbb T = \mathbb R$ these are $x'$ and $x$, for $\mathbb T = h\mathbb Z$ they are a forward difference quotient and $x(t+h)$. The SICA dynamics of susceptibles $x_1$, untreated HIV-infected $x_2$, chronically infected under treatment $x_3$ and AIDS cases $x_4$ is

$$x_1^\Delta = \Lambda - \beta\lambda(t)x_1^\sigma - \nu x_1^\sigma, \qquad x_2^\Delta = \beta\lambda(t)x_1 - (\rho + \phi + \nu)x_2^\sigma + \gamma x_4 + \omega x_3,$$

$$x_3^\Delta = \phi x_2 - (\omega + \nu)x_3^\sigma, \qquad x_4^\Delta = \rho x_2 - (\gamma + \nu + d)x_4^\sigma,$$

with recruitment $\Lambda$, transmission rate $\beta$, natural death $\nu$, treatment rate $\phi$, treatment default rates $\rho$ (from $I = x_2$) and $\omega$ (from $C = x_3$), AIDS treatment rate $\gamma$ and AIDS death rate $d$, all positive, and contact function $\lambda(t) = \frac{\beta}{N}(x_2 + \eta_Cx_3 + \eta_Ax_4)$ with $0\le\eta_C\le1$, $\eta_A\ge1$, where $N = x_1 + x_2 + x_3 + x_4$ is the total population.

**Hypothesis.** $(H_1)$: $\lambda$ is almost periodic with $0 < \lambda^L\le\lambda(t)\le\lambda^U$, where $\lambda^L$ and $\lambda^U$ are the infimum and the supremum of $\lambda$ on $\mathbb T^+$.

**Proposition.** Under $(H_1)$, on $\mathbb T = \mathbb R$, every positive solution and every initial time $t_0$ satisfy: $N(t_0)\le\Lambda/\nu$ implies $N(t)\le\Lambda/\nu$ for all $t\ge t_0$.

The source states that $N\le\Lambda/\nu$ is preserved on every time scale. This fails on $\mathbb T = h\mathbb Z$. On $\mathbb Z$ with $\Lambda=\beta=1$, $\nu=0.1$, $\rho=\phi=\omega=\gamma=d=0.01$, $\eta_C=\eta_A=1$, $\lambda\equiv0.1$ and $x(t_0)=(8.9,1,0.05,0.05)$, the starting population is $N=10=\Lambda/\nu$, and one step gives $N=10.046$. The page therefore restricts the claim to $\mathbb T=\mathbb R$.

## Sources

- Zahra Belarbi, Benaoumeur Bayour, Delfim F. M. Torres, "Uniform stability of dynamic SICA HIV transmission models on time scales", arXiv (2024). Section 4 (invariance of the set $\Omega$, stated before Theorem 4.1). <https://doi.org/10.48550/arXiv.2406.18596>. Published version: Applicationes Mathematicae 51(2) (2024), 163–177, <https://doi.org/10.4064/am2521-6-2024>; locators above refer to the arXiv version.
