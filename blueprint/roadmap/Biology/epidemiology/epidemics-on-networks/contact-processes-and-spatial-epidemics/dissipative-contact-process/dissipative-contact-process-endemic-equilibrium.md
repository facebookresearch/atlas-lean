# Dissipative contact process: endemic equilibrium

This page concerns the mean-field ODE of the dissipative contact process. This ODE describes the process when there are many individuals. The page asks which equilibrium point the ODE has besides the disease-free state, and under which condition on the rates that point exists.

**Setting.** In the dissipative contact process, each individual has an infectivity level in $[0, 1]$, with $0$ meaning healthy. A healthy individual becomes infected, jumping to infectivity $1$, at rate $\lambda$ times the mean infectivity of the population. While infected, its infectivity decays deterministically at rate $\alpha$ (dissipation), and it recovers, jumping to $0$, at rate $r$. Here $\lambda, \alpha, r > 0$ are fixed constants.

**Mean-field ODE.** For an infected fraction $m \in [0,1]$ and a mean infectivity $v \in [0,1]$, the mean-field ODE of the process is

$$\dot m = \lambda(1-m)v - rm, \qquad \dot v = \lambda(1-m)v - (r+\alpha)v.$$

An equilibrium (fixed point) of this ODE is a point $(m, v)$ at which both right-hand sides are zero.

**Lemma.** If $r + \alpha < \lambda$ the ODE has, besides $(0,0)$, the *endemic equilibrium*

$$(m^*, v^*) = \Big(1 - \frac{r+\alpha}{\lambda},\ \frac{r}{r+\alpha}\Big(1 - \frac{r+\alpha}{\lambda}\Big)\Big).$$

## Sources

- Paolo Dai Pra and Elisa Marini, "Noise-induced oscillations for the mean-field dissipative contact process", Electronic Journal of Probability 30 (2025), 1–31, <https://doi.org/10.1214/25-ejp1358>; numbering as in arXiv:2403.03783: Section 3, the display of the nonzero fixed point $(m^*, v^*)$ of the mean-field ODE.
