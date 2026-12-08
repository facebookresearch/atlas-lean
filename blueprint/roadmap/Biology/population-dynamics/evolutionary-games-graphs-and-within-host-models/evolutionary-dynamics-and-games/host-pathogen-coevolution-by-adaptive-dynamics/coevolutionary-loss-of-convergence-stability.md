# Coevolutionary loss of convergence stability

This page concerns what happens to an attracting singular strategy of host resistance and pathogen virulence coevolution when a parameter pushes the trace of the Jacobian of the canonical equation through zero, and what the source shows about evolutionary cycling.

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

**Singular strategies.** A singular strategy is a pair $(x_1^*, x_2^*)$ at which $g_1 = g_2 = 0$. $J$ is the Jacobian matrix of the right-hand side of the canonical equation with respect to $(x_1, x_2)$ at that pair, and $\det J$, $\operatorname{tr} J$ are its determinant and trace. The singular strategy is convergence stable when it is a locally asymptotically stable equilibrium of the canonical equation, which holds when $\det J > 0$ and $\operatorname{tr} J < 0$. In the source's numerical example, $b$, $\alpha$ and $\beta$ have explicit parametric forms. $\beta_2$ measures the strength of the asymmetric interaction in $\beta$, and $a_3$ is a parameter of $\alpha$ whose increase strengthens the trade-off of disease-related mortality.

**Theorem.** Let $(x_1^*, x_2^*)$ be a singular strategy ($g_1 = g_2 = 0$) with $\mathcal R_0 > 1$, and let $J$ be the Jacobian of the canonical equation there. (Loss of convergence stability) If $\det J > 0$ and $\operatorname{tr} J$ crosses $0$ from negative to positive as a parameter varies, a complex-conjugate pair of eigenvalues of $J$ crosses the imaginary axis, the singular strategy loses convergence stability, and the canonical equation may undergo a Hopf bifurcation. The source does not prove that cycles exist or are stable (that would need transversality and a sign condition on the first Lyapunov coefficient). It exhibits numerically a stable limit cycle of resistance and virulence for $\beta_2 = 4.0$, $m_1 = 0.005$, $a_3 = 7.3$ (instability for $7.2 \le a_3 < 8.1$). The source's text says the canonical equation "may admit Hopf bifurcation" and that "the result of evolutionary cycling is illustrated by a numerical simulation example". This statement states only that much.

## Depends on

- [Convergence stability](../../../classification-of-adaptive-dynamics-singular-str/convergence-stable-iff-and-gradient.md)

## Proof depends on

None.

## Expansion

Convergence stability is linear stability of the canonical equation, whose Jacobian is built from second derivatives of $b$, $\alpha$ and $\beta$ weighted by $S^*$, $I^*$ and the mutational speeds.

## Sources

- Y. Yang, C. Ma, J. Zu, "Coevolutionary dynamics of host-pathogen interaction with density-dependent mortality", Journal of Mathematical Biology 85 (2022) 15, Section 3, unnumbered discussion before Theorem 2 and the evolutionary-cycling example (Fig. 3), <https://doi.org/10.1007/s00285-022-01782-8>, PMCID PMC9309463.
