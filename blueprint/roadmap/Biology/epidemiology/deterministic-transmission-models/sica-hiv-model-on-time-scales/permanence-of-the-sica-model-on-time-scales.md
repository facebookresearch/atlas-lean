# Permanence of the SICA model on time scales

This page is about permanence of the SICA model of HIV/AIDS transmission on an arbitrary time scale. It asks whether, for a bounded almost periodic contact function, every compartment of every positive solution is eventually held between two fixed positive levels.

**Model.** Let $\mathbb T^+$ be a time scale (a nonempty closed subset of $(0,\infty)$), with delta derivative $x^\Delta$ and forward jump $x^\sigma(t) = x(\sigma(t))$, where $\sigma(t) = \inf\{\tau\in\mathbb T^+ : \tau > t\}$; for $\mathbb T = \mathbb R$ these are $x'$ and $x$, for $\mathbb T = h\mathbb Z$ they are a forward difference quotient and $x(t+h)$. The SICA dynamics of susceptibles $x_1$, untreated HIV-infected $x_2$, chronically infected under treatment $x_3$ and AIDS cases $x_4$ is

$$x_1^\Delta = \Lambda - \beta\lambda(t)x_1^\sigma - \nu x_1^\sigma, \qquad x_2^\Delta = \beta\lambda(t)x_1 - (\rho + \phi + \nu)x_2^\sigma + \gamma x_4 + \omega x_3,$$

$$x_3^\Delta = \phi x_2 - (\omega + \nu)x_3^\sigma, \qquad x_4^\Delta = \rho x_2 - (\gamma + \nu + d)x_4^\sigma,$$

with recruitment $\Lambda$, transmission rate $\beta$, natural death $\nu$, treatment rate $\phi$, treatment default rates $\rho$ (from $I = x_2$) and $\omega$ (from $C = x_3$), AIDS treatment rate $\gamma$ and AIDS death rate $d$, all positive, and contact function $\lambda(t) = \frac{\beta}{N}(x_2 + \eta_Cx_3 + \eta_Ax_4)$ with $0\le\eta_C\le1$, $\eta_A\ge1$, where $N = x_1 + x_2 + x_3 + x_4$ is the total population.

**Hypothesis.** $(H_1)$: $\lambda$ is almost periodic with $0 < \lambda^L\le\lambda(t)\le\lambda^U$, where $\lambda^L$ and $\lambda^U$ are the infimum and the supremum of $\lambda$ on $\mathbb T^+$.

**Lemma.** Under $(H_1)$, the system is permanent: there are $0 < m\le M$ with $m\le x_i(t)\le M$ eventually for $i = 1,\dots,4$, for every positive solution.

## Expansion

Permanence uses a comparison lemma on time scales: an inequality $y^\Delta\ge b - ay^\sigma$ with $-a$ positively regressive implies $y(t)\ge\frac ba\big[1 + (\frac{ay(t_0)}{b} - 1)e_{\ominus a}(t,t_0)\big]$, and similarly for upper bounds, applied successively to the total population and to each compartment. Here $a, b > 0$ and $y > 0$. The condition that $-a$ is positively regressive means $1 - \mu(t)a > 0$, with graininess $\mu(t) = \sigma(t) - t$. The function $e_{\ominus a}(\cdot,t_0)$ is the time-scale exponential solving $y^\Delta = (\ominus a)y$, $y(t_0) = 1$, where $\ominus a = -a/(1 + \mu a)$.

## Sources

- Zahra Belarbi, Benaoumeur Bayour, Delfim F. M. Torres, "Uniform stability of dynamic SICA HIV transmission models on time scales", arXiv (2024). Lemma 3.2 (Section 3). <https://doi.org/10.48550/arXiv.2406.18596>. Published version: Applicationes Mathematicae 51(2) (2024), 163–177, <https://doi.org/10.4064/am2521-6-2024>; locators above refer to the arXiv version.
