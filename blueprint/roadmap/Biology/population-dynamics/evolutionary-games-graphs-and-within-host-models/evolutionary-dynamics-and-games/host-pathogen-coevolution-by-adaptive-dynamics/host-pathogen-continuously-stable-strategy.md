# Host-pathogen continuously stable strategy

This page asks when the coevolution of host resistance and pathogen virulence, in a susceptible-infected model with density-dependent mortality, comes to rest at a singular strategy that both attracts the coevolution and cannot be invaded by nearby mutants.

**Ecological model.** Susceptible hosts $S$ and infected hosts $I$ (which neither reproduce nor recover), with total density $N = S + I$ and density-dependent mortality $m(N) = m_0 + m_1 N$, obey

$$\dot S = b(x_1)S - \beta(x_1 - x_2)SI - m(N)S, \qquad \dot I = \beta(x_1 - x_2)SI - \alpha(x_2)I - m(N)I,$$

where $x_1$ is host resistance, $x_2$ pathogen virulence, $b$ the birth rate of susceptible hosts, $\beta$ the transmission rate, $\alpha$ the disease-related death rate, $m_0$ the natural death rate and $m_1 > 0$ the strength of density dependence. Here $b' < 0$ (resistance is costly), $\alpha' > 0$ (virulence kills the host) and $\beta$ is decreasing in $x_1 - x_2$ (an asymmetric interaction). Infection can spread iff

$$\mathcal R_0 = \frac{\beta(x_1 - x_2)\,(b(x_1) - m_0)}{(b(x_1) + \alpha(x_2))\,m_1} > 1,$$

and then the endemic equilibrium $(S^*, I^*)$ is globally asymptotically stable in the open positive quadrant. Write $N^* = S^* + I^*$.

**Invasion fitness and canonical equation.** A rare mutant host $y_1$ or pathogen $y_2$ in the resident community at $(S^*, I^*)$ has invasion fitness

$$f_1(y_1; x_1, x_2) = b(y_1) - \beta(y_1 - x_2)I^* - m(N^*), \qquad f_2(y_2; x_1, x_2) = \beta(x_1 - y_2)S^* - \alpha(y_2) - m(N^*),$$

and successful invasion leads to trait substitution. With small rare mutations (probabilities $\mu_i$, variances $\sigma_i^2$),

$$\frac{dx_1}{d\tau} = \tfrac12\mu_1\sigma_1^2 S^*\,g_1, \qquad \frac{dx_2}{d\tau} = \tfrac12\mu_2\sigma_2^2 I^*\,g_2, \qquad g_i = \frac{\partial f_i}{\partial y_i}\Big|_{y_i = x_i}.$$

Here $\tau$ is evolutionary time. $\mu_1$ (resp. $\mu_2$) is the probability that a birth event in the host (resp. pathogen) is a mutant, and $\sigma_1^2$ (resp. $\sigma_2^2$) is the variance of the phenotypic effect of a host (resp. pathogen) mutation. $g_1, g_2$ are the selection gradients.

**Singular strategies.** A singular strategy is a pair $(x_1^*, x_2^*)$ at which $g_1 = g_2 = 0$. $J$ is the Jacobian matrix of the right-hand side of the canonical equation with respect to $(x_1, x_2)$ at that pair. The singular strategy is convergence stable when it is a locally asymptotically stable equilibrium of the canonical equation. It is evolutionarily stable when no nearby mutant can invade, that is, when each $f_i$ has a local maximum in $y_i$ at $y_i = x_i^*$. It is a continuously stable strategy when it is both. At a singular strategy, $S^*, I^*$ are the endemic equilibrium for $(x_1^*, x_2^*)$ and $\beta''$ stands for $\beta''(x_1^* - x_2^*)$.

**Theorem.** Let $(x_1^*, x_2^*)$ be a singular strategy ($g_1 = g_2 = 0$) with $\mathcal R_0 > 1$, and let $J$ be the Jacobian of the canonical equation there. (Continuously stable strategy) If $\det J > 0$, $\operatorname{tr} J < 0$ and both $\partial^2 f_1/\partial y_1^2 = b''(x_1^*) - \beta''I^* < 0$ and $\partial^2 f_2/\partial y_2^2 = \beta''S^* - \alpha''(x_2^*) < 0$, the singular strategy is convergence stable and evolutionarily stable: coevolution ends in one monomorphic host and one monomorphic pathogen.

## Depends on

- [Convergence stability](../../../classification-of-adaptive-dynamics-singular-str/convergence-stable-iff-and-gradient.md)

## Proof depends on

- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

Global stability of $(S^*, I^*)$ uses $V = S - S^* - S^*\ln(S/S^*) + I - I^* - I^*\ln(I/I^*)$, for which $\dot V = -m_1\big((S - S^*) + (I - I^*)\big)^2 \le 0$, and LaSalle's principle. The invasion fitness is the per-capita growth rate of a mutant at low density in the resident environment fixed by $(S^*, I^*)$. Convergence stability is linear stability of the canonical equation, whose Jacobian is built from second derivatives of $b$, $\alpha$ and $\beta$ weighted by $S^*$, $I^*$ and the mutational speeds. Evolutionary stability requires each player's fitness to have a local maximum at its own resident trait. Accelerating costs ($b'' < 0$ and $\alpha'' > 0$, so that both costs grow faster than linearly; the source calls such a decreasing $b$ convex) favour a continuously stable outcome.

## Sources

- Y. Yang, C. Ma, J. Zu, "Coevolutionary dynamics of host-pathogen interaction with density-dependent mortality", Journal of Mathematical Biology 85 (2022) 15, Theorem 1, <https://doi.org/10.1007/s00285-022-01782-8>, PMCID PMC9309463.
