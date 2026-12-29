# Local stability of the endemic equilibrium of the heroin epidemic model

Consider the heroin epidemic model with information-driven prevention. Let $S$ be susceptibles, $U_1$ heroin users not in treatment, $U_2$ users in treatment, $E$ individuals in preventive education, and $Z$ the density of information about the harms of heroin. With recruitment $\Lambda$, natural death rate $\mu$, initiation rate $\beta_1$ (through contact with untreated users), relapse rate $\beta_2$ of treated users through contact with untreated users, treatment-entry rate $p$, heroin-induced death rates $\delta_1, \delta_2$, rate $\theta$ of leaving education, information response $u_1 \rho S Z$, information production $a U_1 / (1 + b U_1)$ and information decay $a_0$, all nonnegative with $\mu > 0$ and $a_0 > 0$:

$$ \dot U_1 = \beta_1 S U_1 - p U_1 + \beta_2 U_1 U_2 - (\mu + \delta_1) U_1, \qquad \dot U_2 = p U_1 - \beta_2 U_1 U_2 - (\mu + \delta_2) U_2, $$

$$ \dot S = \Lambda - \beta_1 S U_1 - \mu S + \theta E - u_1 \rho S Z, \qquad \dot E = u_1 \rho S Z - (\mu + \theta) E, \qquad \dot Z = \frac{a U_1}{1 + b U_1} - a_0 Z. $$

Its heroin-free equilibrium is $E_0 = (S, U_1, U_2, E, Z) = (\Lambda/\mu, 0, 0, 0, 0)$, and its basic reproduction number (next-generation matrix) is

$$ R_0 = \frac{\beta_1 \Lambda}{\mu(\mu + \delta_1 + p)}. $$

Let $E_1 = (S^*, U_1^*, U_2^*, E^*, Z^*)$ be an endemic equilibrium ($U_1^* > 0$), and let $\Theta_1, \dots, \Theta_5$ be the coefficients of the characteristic polynomial $\lambda^5 + \Theta_1 \lambda^4 + \Theta_2 \lambda^3 + \Theta_3 \lambda^2 + \Theta_4 \lambda + \Theta_5$ of the Jacobian of the system at $E_1$ (given explicitly in the source's (7)–(8)).

**Theorem.** If $R_0 > 1$ and the five leading principal minors of the Hurwitz matrix of this polynomial, whose rows are $(\Theta_1, \Theta_3, \Theta_5, 0, 0)$, $(1, \Theta_2, \Theta_4, 0, 0)$, $(0, \Theta_1, \Theta_3, \Theta_5, 0)$, $(0, 1, \Theta_2, \Theta_4, 0)$ and $(0, 0, \Theta_1, \Theta_3, \Theta_5)$, are positive (the Routh–Hurwitz conditions), then $E_1$ is locally asymptotically stable.

## Remarks

The source's claims beyond the statement above. The source states Theorem 3.3 (Section 3.1) under its conditions (6) on $\Theta_1, \dots, \Theta_5$:

$$ \Theta_i > 0 \ (i = 2, \dots, 5), \qquad \Theta_1 \Theta_2 \Theta_3 > \Theta_3^2 + \Theta_1^2 \Theta_4, $$

$$ (\Theta_1 \Theta_4 - \Theta_5)(\Theta_1 \Theta_2 \Theta_3 - \Theta_3^2 - \Theta_1^2 \Theta_4) > \Theta_5 (\Theta_1 \Theta_2 - \Theta_3)^2 + \Theta_1 \Theta_5^2, $$

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Routh–Hurwitz criterion](../../../../../../Analysis/numerical-analysis/discretization-of-differential-equations/linear-multistep-methods/absolute-stability-and-a-stability/routh-hurwitz-criterion.md)

## Sources

- P. T. Sowndarrajan, L. Shangerganesh, A. Debbouche, D. F. M. Torres, "Optimal control of a heroin epidemic mathematical model", Optimization 71 (2022), 3107–3131, <https://doi.org/10.1080/02331934.2021.2009823>. Published version of arXiv:2111.05906, cited next; locators there refer to the arXiv version.
- Puthur Thangaraj Sowndarrajan, Lingeshwaran Shangerganesh, Amar Debbouche, Delfim F. M. Torres, "Optimal control of a heroin epidemic mathematical model", arXiv (2021). Section 3.1 (endemic equilibria), Theorem 3.3 with conditions (6) and coefficients (7)–(8). <https://doi.org/10.48550/arXiv.2111.05906>
