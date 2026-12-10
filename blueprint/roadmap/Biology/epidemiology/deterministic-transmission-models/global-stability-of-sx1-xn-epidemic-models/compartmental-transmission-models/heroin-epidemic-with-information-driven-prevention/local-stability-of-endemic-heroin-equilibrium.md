# Local stability of endemic heroin equilibrium

This page concerns the endemic equilibrium of a heroin epidemic model with treatment and information-driven preventive education. At this equilibrium, heroin use persists. The page gives the conditions under which the equilibrium is locally asymptotically stable.

**Model.** Let $S$ be susceptibles, $U_1$ heroin users not in treatment, $U_2$ users in treatment, $E$ individuals in preventive education, and $Z$ the density of information about the harms of heroin. With recruitment $\Lambda$, natural death rate $\mu$, initiation rate $\beta_1$ (through contact with untreated users), relapse rate $\beta_2$ of treated users through contact with untreated users, treatment-entry rate $p$, heroin-induced death rates $\delta_1, \delta_2$, rate $\theta$ of leaving education, information response $u_1 \rho S Z$, information production $a U_1 / (1 + b U_1)$ and information decay $a_0$:

$$ \dot U_1 = \beta_1 S U_1 - p U_1 + \beta_2 U_1 U_2 - (\mu + \delta_1) U_1, \qquad \dot U_2 = p U_1 - \beta_2 U_1 U_2 - (\mu + \delta_2) U_2, $$

$$ \dot S = \Lambda - \beta_1 S U_1 - \mu S + \theta E - u_1 \rho S Z, \qquad \dot E = u_1 \rho S Z - (\mu + \theta) E, \qquad \dot Z = \frac{a U_1}{1 + b U_1} - a_0 Z. $$

In these equations $u_1$ is the response intensity through information, $\rho$ the rate of information interaction, $a$ the growth rate of information and $b$ its saturation constant. The basic reproduction number of the model is $R_0 = \frac{\beta_1 \Lambda}{\mu(\mu + \delta_1 + p)}$.

**Endemic equilibrium and Routh-Hurwitz conditions.** An endemic equilibrium $E_1 = (S^*, U_1^*, U_2^*, E^*, Z^*)$ is an equilibrium of the system with $U_1^* > 0$. At such an equilibrium, $U_2^* = p U_1^*/(\beta_2 U_1^* + \mu + \delta_2)$, $Z^* = a U_1^*/(a_0(1 + b U_1^*))$ and $E^* = u_1 \rho S^* Z^*/(\mu + \theta)$. Let $J(E_1)$ be the Jacobian matrix of the right-hand side of the system at $E_1$. Write its characteristic polynomial as $\lambda^5 + \Theta_1 \lambda^4 + \Theta_2 \lambda^3 + \Theta_3 \lambda^2 + \Theta_4 \lambda + \Theta_5$.

The Routh-Hurwitz conditions for this polynomial are the inequalities on its coefficients under which all its roots have negative real parts. The source writes them as $\Theta_i > 0$ for $i = 2, \dots, 5$, $\Theta_1\Theta_2\Theta_3 > \Theta_3^2 + \Theta_1^2\Theta_4$ and $(\Theta_1\Theta_4 - \Theta_5)(\Theta_1\Theta_2\Theta_3 - \Theta_3^2 - \Theta_1^2\Theta_4) > \Theta_5(\Theta_1\Theta_2 - \Theta_3)^2 + \Theta_1\Theta_5^2$. The source also notes that $\Theta_1 > 0$ always holds.

**Theorem.** If $R_0 > 1$, the endemic equilibrium $E_1 = (S^*, U_1^*, U_2^*, E^*, Z^*)$ is locally asymptotically stable provided the Routh-Hurwitz conditions for the fifth-degree characteristic polynomial of the Jacobian at $E_1$ hold.

## Depends on

- [Basic reproduction number of the heroin model](basic-reproduction-number-of-the-heroin-model.md)

## Proof depends on

None.

## Sources

- P. T. Sowndarrajan, L. Shangerganesh, A. Debbouche, D. F. M. Torres, "Optimal control of a heroin epidemic mathematical model", Optimization 71 (2022), 3107–3131, <https://doi.org/10.1080/02331934.2021.2009823>. Published version of arXiv:2111.05906, cited next; locators there refer to the arXiv version.
- Puthur Thangaraj Sowndarrajan, Lingeshwaran Shangerganesh, Amar Debbouche, Delfim F. M. Torres, "Optimal control of a heroin epidemic mathematical model", arXiv (2021). Theorem 3.3. <https://doi.org/10.48550/arXiv.2111.05906>
