# Global stability of the heroin-free equilibrium

Consider the heroin epidemic model with information-driven prevention. Let $S$ be susceptibles, $U_1$ heroin users not in treatment, $U_2$ users in treatment, $E$ individuals in preventive education, and $Z$ the density of information about the harms of heroin. With recruitment $\Lambda$, natural death rate $\mu$, initiation rate $\beta_1$ (through contact with untreated users), relapse rate $\beta_2$ of treated users through contact with untreated users, treatment-entry rate $p$, heroin-induced death rates $\delta_1, \delta_2$, rate $\theta$ of leaving education, information response $u_1 \rho S Z$, information production $a U_1 / (1 + b U_1)$ and information decay $a_0$, all nonnegative with $\mu > 0$ and $a_0 > 0$:

$$ \dot U_1 = \beta_1 S U_1 - p U_1 + \beta_2 U_1 U_2 - (\mu + \delta_1) U_1, \qquad \dot U_2 = p U_1 - \beta_2 U_1 U_2 - (\mu + \delta_2) U_2, $$

$$ \dot S = \Lambda - \beta_1 S U_1 - \mu S + \theta E - u_1 \rho S Z, \qquad \dot E = u_1 \rho S Z - (\mu + \theta) E, \qquad \dot Z = \frac{a U_1}{1 + b U_1} - a_0 Z. $$

Let

$$ D = \Bigl\{ (S, U_1, U_2, E, Z) \in \mathbb{R}_+^5 : 0 \le S + U_1 + U_2 + E \le \frac{\Lambda}{\mu},\ 0 \le Z \le \frac{a\Lambda}{a_0 \mu} \Bigr\} $$

be its positively invariant feasible region. Its heroin-free equilibrium is $E_0 = (S, U_1, U_2, E, Z) = (\Lambda/\mu, 0, 0, 0, 0)$.

**Theorem.** If $\dfrac{\beta_1 \Lambda}{\mu(\mu + \delta_1)} < 1$, then $E_0$ is Lyapunov stable in $D$ and attracts every forward solution starting in $D$.

## Depends on

- [Positive invariance of the feasible region of the heroin epidemic model](positive-invariance-of-the-heroin-model-region.md)

## Proof depends on

- [Positive invariance of the feasible region of the heroin epidemic model](positive-invariance-of-the-heroin-model-region.md)
- [LaSalle's invariance principle](../../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Sources

- P. T. Sowndarrajan, L. Shangerganesh, A. Debbouche, D. F. M. Torres, "Optimal control of a heroin epidemic mathematical model", Optimization 71 (2022), 3107–3131, <https://doi.org/10.1080/02331934.2021.2009823>. Published version of arXiv:2111.05906, cited next; locators there refer to the arXiv version.
- Puthur Thangaraj Sowndarrajan, Lingeshwaran Shangerganesh, Amar Debbouche, Delfim F. M. Torres, "Optimal control of a heroin epidemic mathematical model", arXiv (2021). Section 2 (feasible region $D$), Theorem 3.2. <https://doi.org/10.48550/arXiv.2111.05906>
