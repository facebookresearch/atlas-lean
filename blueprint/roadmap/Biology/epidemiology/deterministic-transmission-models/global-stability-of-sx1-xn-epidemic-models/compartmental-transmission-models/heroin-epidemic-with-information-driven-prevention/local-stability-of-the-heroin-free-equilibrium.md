# Local stability of the heroin-free equilibrium

This page concerns the heroin-free equilibrium of a heroin epidemic model with treatment and information-driven preventive education. It asks when the basic reproduction number guarantees that small perturbations of this drug-free state die out.

**Model.** Let $S$ be susceptibles, $U_1$ heroin users not in treatment, $U_2$ users in treatment, $E$ individuals in preventive education, and $Z$ the density of information about the harms of heroin. With recruitment $\Lambda$, natural death rate $\mu$, initiation rate $\beta_1$ (through contact with untreated users), relapse rate $\beta_2$ of treated users through contact with untreated users, treatment-entry rate $p$, heroin-induced death rates $\delta_1, \delta_2$, rate $\theta$ of leaving education, information response $u_1 \rho S Z$, information production $a U_1 / (1 + b U_1)$ and information decay $a_0$:

$$ \dot U_1 = \beta_1 S U_1 - p U_1 + \beta_2 U_1 U_2 - (\mu + \delta_1) U_1, \qquad \dot U_2 = p U_1 - \beta_2 U_1 U_2 - (\mu + \delta_2) U_2, $$

$$ \dot S = \Lambda - \beta_1 S U_1 - \mu S + \theta E - u_1 \rho S Z, \qquad \dot E = u_1 \rho S Z - (\mu + \theta) E, \qquad \dot Z = \frac{a U_1}{1 + b U_1} - a_0 Z. $$

In these equations $u_1$ is the response intensity through information, $\rho$ the rate of information interaction, $a$ the growth rate of information and $b$ its saturation constant. The heroin-free equilibrium is $E_0 = (\Lambda/\mu, 0, 0, 0, 0)$, with coordinates $(S, U_1, U_2, E, Z)$. The basic reproduction number $R_0$ is the spectral radius of the model's next-generation matrix, namely $R_0 = \frac{\beta_1 \Lambda}{\mu(\mu + \delta_1 + p)}$.

**Theorem.** If $R_0 < 1$, $E_0$ is locally asymptotically stable.

## Depends on

- [Basic reproduction number of the heroin model](basic-reproduction-number-of-the-heroin-model.md)
- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Expansion

The Jacobian at $E_0$ is block triangular, with eigenvalues $-\mu$, $-(\mu+\theta)$, $-a_0$, $-(\mu + \delta_2)$ and $(\mu + \delta_1 + p)(R_0 - 1)$. All of these eigenvalues are negative when $R_0 < 1$.

## Sources

- P. T. Sowndarrajan, L. Shangerganesh, A. Debbouche, D. F. M. Torres, "Optimal control of a heroin epidemic mathematical model", Optimization 71 (2022), 3107–3131, <https://doi.org/10.1080/02331934.2021.2009823>. Published version of arXiv:2111.05906, cited next; locators there refer to the arXiv version.
- Puthur Thangaraj Sowndarrajan, Lingeshwaran Shangerganesh, Amar Debbouche, Delfim F. M. Torres, "Optimal control of a heroin epidemic mathematical model", arXiv (2021). Theorem 3.1. <https://doi.org/10.48550/arXiv.2111.05906>
