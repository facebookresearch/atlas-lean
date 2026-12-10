# Global threshold of the heterogeneous SIS model

This page treats the deterministic susceptible–infected–susceptible (SIS) model of a population divided by a heterogeneity state. It asks how many steady states the model has and which of them attract the solutions, both with and without import of infection from outside the population.

**Model.** Individuals have a heterogeneity state (h-state) $\omega$ in a measure space $\Omega$ with population density $f(\omega)$. Susceptible and infected densities $S(t,\omega) + I(t,\omega) = f(\omega)$ evolve from initial data $I(0,\omega) = I_0(\omega)$ by

$$\partial_tI(t,\omega) = \big(\beta(\omega)J(t) + \eta(\omega)\big)\big(f(\omega) - I(t,\omega)\big) - \gamma(\omega)I(t,\omega), \qquad J(t) = \int_\Omega q(\omega)I(t,\omega)\,d\omega,$$

where $q > 0$ almost everywhere weighs each h-state's contribution to the force of infection (normalized so that $\int qf = 1$), $\beta(\omega)$ is the transmission rate, $\gamma(\omega)$ the recovery rate (both bounded and bounded below by some $\varepsilon > 0$) and $\eta(\omega)\ge0$ a bounded external import rate of infection. Write $\eta > 0$ if $\eta f > 0$ on a set of positive measure, and $\eta = 0$ otherwise. A steady state is a solution $I(\omega)$ that does not depend on $t$. We write $I_0\not\equiv0$ when $I_0$ is not zero almost everywhere on $\Omega$.

**Theorem.** (With import.) If $\eta > 0$, there is a unique steady state, and it is globally asymptotically stable. (Without import.) If $\eta = 0$, let $R_0 = \int_\Omega q(\omega)f(\omega)\frac{\beta(\omega)}{\gamma(\omega)}\,d\omega$. If $R_0\le1$, the disease-free state $I\equiv0$ is the unique steady state and is globally asymptotically stable. If $R_0 > 1$ there are exactly two steady states: $I\equiv0$, which is unstable, and an endemic state $I^\ast(\omega) = \frac{f(\omega)\beta(\omega)J^\ast}{\beta(\omega)J^\ast + \gamma(\omega)}$, with $J^\ast > 0$ the unique positive root of $\int_\Omega\frac{q f\beta}{\beta J + \gamma}\,d\omega = 1$, which is globally asymptotically stable for all initial data with $I_0\not\equiv0$.

## Expansion

For fixed $J(t)$ the equation for each $\omega$ is linear and relaxes towards $f(\beta J + \eta)/(\beta J + \eta + \gamma)$, which is increasing in $J$; integrating against $q$ gives a scalar monotone feedback for $J$, from which $J(t)$ converges and the sign of $\partial_tI$ is determined pointwise. Steady states correspond to fixed points of $J\mapsto\int\frac{qf(\beta J + \eta)}{\beta J + \eta + \gamma}$, a concave increasing map: with $\eta > 0$ it has a unique positive fixed point, and with $\eta = 0$ its slope at $0$ is $R_0$, so a positive fixed point exists iff $R_0 > 1$. Thus heterogeneity changes the threshold only through the weighted average defining $R_0$, not the qualitative global dynamics.

## Sources

- Andreas Widder, Christian Kuehn, "Heterogeneous population dynamics and scaling laws near epidemic outbreaks", arXiv (2014). Section 4, Theorem 1. <https://doi.org/10.48550/arXiv.1411.7323>. Published version: Mathematical Biosciences and Engineering 13(5) (2016), 1093–1118, <https://doi.org/10.3934/mbe.2016032>; the locator above refers to the arXiv version.
