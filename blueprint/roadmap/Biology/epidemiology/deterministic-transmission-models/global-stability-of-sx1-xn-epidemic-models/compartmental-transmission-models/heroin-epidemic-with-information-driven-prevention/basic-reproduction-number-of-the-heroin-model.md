# Basic reproduction number of the heroin model

This page computes the basic reproduction number of a heroin epidemic model in which information about the harms of heroin moves susceptibles into preventive education. The basic reproduction number is the expected number of people a single untreated user initiates into heroin use, and it comes from the next-generation matrix method.

**Model.** Let $S$ be susceptibles, $U_1$ heroin users not in treatment, $U_2$ users in treatment, $E$ individuals in preventive education, and $Z$ the density of information about the harms of heroin. With recruitment $\Lambda$, natural death rate $\mu$, initiation rate $\beta_1$ (through contact with untreated users), relapse rate $\beta_2$ of treated users through contact with untreated users, treatment-entry rate $p$, heroin-induced death rates $\delta_1, \delta_2$, rate $\theta$ of leaving education, information response $u_1 \rho S Z$, information production $a U_1 / (1 + b U_1)$ and information decay $a_0$:

$$ \dot U_1 = \beta_1 S U_1 - p U_1 + \beta_2 U_1 U_2 - (\mu + \delta_1) U_1, \qquad \dot U_2 = p U_1 - \beta_2 U_1 U_2 - (\mu + \delta_2) U_2, $$

$$ \dot S = \Lambda - \beta_1 S U_1 - \mu S + \theta E - u_1 \rho S Z, \qquad \dot E = u_1 \rho S Z - (\mu + \theta) E, \qquad \dot Z = \frac{a U_1}{1 + b U_1} - a_0 Z. $$

In these equations $u_1$ is the response intensity through information, $\rho$ the rate of information interaction, $a$ the growth rate of information and $b$ its saturation constant. The heroin-free equilibrium is $E_0 = (\Lambda/\mu, 0, 0, 0, 0)$, with coordinates $(S, U_1, U_2, E, Z)$.

**Next-generation matrix.** For $x = (U_1, U_2, S, E, Z)^T$, write the system as $\dot x = \mathcal F(x) - \mathcal V(x)$. Here $\mathcal F(x) = (\beta_1 S U_1 + \beta_2 U_1 U_2, 0, 0, 0, 0)^T$ is the rate of new addictions and $\mathcal V(x)$ is the rate of transfer of individuals. Let $F$ and $V$ be the derivatives $D\mathcal F(E_0)$ and $D\mathcal V(E_0)$ restricted to the infected components $U_1, U_2, Z$. The basic reproduction number $R_0$ is the spectral radius of the next-generation matrix $F V^{-1}$.

**Proposition.** The basic reproduction number (next-generation matrix) of the model is

$$ R_0 = \frac{\beta_1 \Lambda}{\mu(\mu + \delta_1 + p)}. $$

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

Only $U_1$ is an infected compartment that generates new infections. Linearizing at $E_0$, new users arrive at rate $\beta_1 (\Lambda/\mu) U_1$ and leave $U_1$ at rate $(\mu + \delta_1 + p)$, so the next-generation matrix reduces to the scalar $R_0$.

## Sources

- P. T. Sowndarrajan, L. Shangerganesh, A. Debbouche, D. F. M. Torres, "Optimal control of a heroin epidemic mathematical model", Optimization 71 (2022), 3107–3131, <https://doi.org/10.1080/02331934.2021.2009823>. Published version of arXiv:2111.05906, cited next; locators there refer to the arXiv version.
- Puthur Thangaraj Sowndarrajan, Lingeshwaran Shangerganesh, Amar Debbouche, Delfim F. M. Torres, "Optimal control of a heroin epidemic mathematical model", arXiv (2021). Section 2, subsection "Basic reproduction number". <https://doi.org/10.48550/arXiv.2111.05906>
