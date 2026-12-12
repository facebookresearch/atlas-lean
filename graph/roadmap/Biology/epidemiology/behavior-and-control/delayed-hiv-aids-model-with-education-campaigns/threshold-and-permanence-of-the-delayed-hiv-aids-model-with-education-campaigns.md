# Threshold for the disease-free equilibrium of the delayed HIV/AIDS model with education campaigns

**Model.** A population with recruitment rate $B$ is split into general susceptibles $S_0$ (exposed to information and education campaigns), susceptibles $S_1$ who adopted abstinence or faithfulness, susceptibles $S_2$ who adopted condom use, infected individuals $I$, and a removed class $R$ of individuals who will never be infected. The density $Z$ of campaign information grows in proportion to the number of infections and decays at rate $\eta$. With an intracellular delay $u \ge 0$ before newly infected individuals become infectious, the subsystem without $R$ reads

$$S_0'(t) = B - \gamma S_0(t)Z(t) - \beta_0S_0(t)I(t-u) - \mu S_0(t),$$

$$S_j'(t) = \gamma_j S_0(t)Z(t) - \beta_jS_j(t)I(t-u) - \mu S_j(t), \quad j = 1, 2,$$

$$Z'(t) = qI(t) - \eta Z(t), \qquad I'(t) = \sum_{j=0}^{2}\beta_jS_j(t)I(t-u) - (\mu + d)I(t),$$

where $\gamma = \gamma_0 + \gamma_1 + \gamma_2$ ($\gamma_0$ is the rate of moving to $R$), all parameters $B, \mu, d, q, \eta, \gamma_0, \gamma_1, \gamma_2, \beta_0, \beta_1, \beta_2$ are positive, and $\beta_j$ is the transmission rate of the class $S_j$ under the delay $u$. The disease-free equilibrium is $E^0 = (B/\mu, 0, 0, 0, 0)$, and the *critical death rate* is

$$\mathcal{D}_0 = \frac{\mu + d}{B/\mu},$$

the per capita death rate of an infective in an entirely susceptible population. An equilibrium is *linearly stable* if every root $\zeta \in \mathbb{C}$ of the characteristic equation $\det(\zeta I - \mathcal M_u(\zeta)) = 0$ of the linearization at it, whose delayed terms carry the factor $e^{-\zeta u}$, has negative real part.

**Theorem (disease-free equilibrium).** For every delay $u \ge 0$, $E^0$ is linearly stable if and only if $\beta_0 < \mathcal{D}_0$.

## Remarks

The source's claims beyond the statement above have pages of their own: the [threshold in terms of the basic reproduction number](one-lt-r-iff.md), the [global attractivity of $E^0$](tendsto-disease-free.md) when $\max\{\beta_0, \beta_1, \beta_2\} \le \mathcal{D}_0$, the [unique endemic equilibrium](exists-unique-endemic-equilibrium.md) when $\beta_0 > \mathcal{D}_0$, its [linear stability without delay](endemic-is-linearly-stable-of-u-eq-zero.md) for $\beta_0$ in an interval above $\mathcal{D}_0$ when $\frac{q}{\eta}(\beta_1\gamma_1 + \beta_2\gamma_2) \le \mathcal{D}_0\big(\mathcal{D}_0 + \frac{q}{\eta}\gamma\big)$, the [permanence of the infection](permanence.md) and the [upper bound on its limit superior](eventually-i-le-of-d-lt.md) when $\beta_0 = \max_j \beta_j > \mathcal{D}_0$, and the [monotonicity of that bound in the transmission rate](permanence-bound-le.md).

## Expansion

At $E^0$ only $S_0$ is present, so the linearized infected equation is the scalar delay equation $I' = \beta_0(B/\mu)I(t-u) - (\mu + d)I$; its roots all have negative real part exactly when $\beta_0B/\mu < \mu + d$, whatever the delay.

## Sources

- D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with education campaigns", arXiv:2101.05925 (2021): model in Section 1.1; Theorem 1.1 (first statement, stability of the disease-free equilibrium), stated in Section 1.2 and proved in Section 3 (Lemma 3.1). <https://doi.org/10.48550/arXiv.2101.05925>. Published version: Computational and Applied Mathematics 40(6) (2021), article 210, <https://doi.org/10.1007/s40314-021-01601-8>; locators above refer to the arXiv version.
