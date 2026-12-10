# Host or pathogen evolutionary branching

This page asks when, at an attracting singular strategy of the coevolution of host resistance and pathogen virulence with density-dependent mortality, disruptive selection splits the host or the pathogen into two coexisting strains.

**Ecological model.** Susceptible hosts $S$ and infected hosts $I$ (which neither reproduce nor recover), with total density $N = S + I$ and density-dependent mortality $m(N) = m_0 + m_1 N$, obey

$$\dot S = b(x_1)S - \beta(x_1 - x_2)SI - m(N)S, \qquad \dot I = \beta(x_1 - x_2)SI - \alpha(x_2)I - m(N)I,$$

where $x_1$ is host resistance, $x_2$ pathogen virulence, $b$ the birth rate of susceptible hosts, $\beta$ the transmission rate, $\alpha$ the disease-related death rate, $m_0$ the natural death rate and $m_1 > 0$ the strength of density dependence. Here $b' < 0$ (resistance is costly), $\alpha' > 0$ (virulence kills the host) and $\beta$ is decreasing in $x_1 - x_2$ (an asymmetric interaction). Infection can spread iff

$$\mathcal R_0 = \frac{\beta(x_1 - x_2)\,(b(x_1) - m_0)}{(b(x_1) + \alpha(x_2))\,m_1} > 1,$$

and then the endemic equilibrium $(S^*, I^*)$ is globally asymptotically stable in the open positive quadrant. Write $N^* = S^* + I^*$.

**Invasion fitness and canonical equation.** A rare mutant host $y_1$ or pathogen $y_2$ in the resident community at $(S^*, I^*)$ has invasion fitness

$$f_1(y_1; x_1, x_2) = b(y_1) - \beta(y_1 - x_2)I^* - m(N^*), \qquad f_2(y_2; x_1, x_2) = \beta(x_1 - y_2)S^* - \alpha(y_2) - m(N^*),$$

and successful invasion leads to trait substitution. With small rare mutations (probabilities $\mu_i$, variances $\sigma_i^2$),

$$\frac{dx_1}{d\tau} = \tfrac12\mu_1\sigma_1^2 S^*\,g_1, \qquad \frac{dx_2}{d\tau} = \tfrac12\mu_2\sigma_2^2 I^*\,g_2, \qquad g_i = \frac{\partial f_i}{\partial y_i}\Big|_{y_i = x_i}.$$

Here $\tau$ is evolutionary time. $\mu_1$ (resp. $\mu_2$) is the probability that a birth event in the host (resp. pathogen) is a mutant, and $\sigma_1^2$ (resp. $\sigma_2^2$) is the variance of the phenotypic effect of a host (resp. pathogen) mutation.

**Singular strategies and branching.** A singular strategy is a pair $(x_1^*, x_2^*)$ at which $g_1 = g_2 = 0$. It is convergence stable when it is a locally asymptotically stable equilibrium of the canonical equation. At a singular strategy, $S^*, I^*$ are the endemic equilibrium for $(x_1^*, x_2^*)$ and $\beta''$ stands for $\beta''(x_1^* - x_2^*)$. A player's fitness $f_i$ is locally convex (resp. concave) in its own mutant trait when $\partial^2 f_i/\partial y_i^2 > 0$ (resp. $< 0$) at $y_i = x_i^*$, where $\partial^2 f_1/\partial y_1^2 = b''(x_1^*) - \beta''I^*$ and $\partial^2 f_2/\partial y_2^2 = \beta''S^* - \alpha''(x_2^*)$. The mutual-invasibility inequality for the host says that near $x_1^*$ a mutant and a resident host can each invade the other: $f_1(y_1; x_1, x_2^*) > 0$ and $f_1(x_1; y_1, x_2^*) > 0$ for nearby $x_1 \ne y_1$, where in the second fitness $y_1$ is the resident. The one for the pathogen is the same statement with $f_2$ and the virulence trait. Evolutionary branching means that the monomorphic population of that player splits into two coexisting phenotypic clusters.

**Theorem.** Let $(x_1^*, x_2^*)$ be a singular strategy with $\mathcal R_0 > 1$. If the singular strategy is convergence stable but the host (resp. pathogen) fitness is locally convex in its own mutant trait, with the corresponding mutual-invasibility inequality, and the other player's fitness is locally concave in its own trait ($\beta''S^* - \alpha''(x_2^*) < 0$ for host branching, $b''(x_1^*) - \beta''I^* < 0$ for pathogen branching), evolutionary branching of host resistance (resp. pathogen virulence) occurs, leading to dimorphic hosts (resp. pathogens).

## Depends on

- [Convergence stability](../../../classification-of-adaptive-dynamics-singular-str/convergence-stable-iff-and-gradient.md)
- [Evolutionary branching point](../../../classification-of-adaptive-dynamics-singular-str/branching-point.md)

## Proof depends on

None.

## Expansion

Evolutionary stability requires each player's fitness to have a local maximum at its own resident trait, and branching needs that to fail for one player. Decelerating costs together with a sharply asymmetric transmission function favour branching. After host branching, two host strains coexist with one pathogen, and after pathogen branching two pathogen strains coexist with one host.

## Sources

- Y. Yang, C. Ma, J. Zu, "Coevolutionary dynamics of host-pathogen interaction with density-dependent mortality", Journal of Mathematical Biology 85 (2022) 15, Theorem 2 (I) and (II), <https://doi.org/10.1007/s00285-022-01782-8>, PMCID PMC9309463.
