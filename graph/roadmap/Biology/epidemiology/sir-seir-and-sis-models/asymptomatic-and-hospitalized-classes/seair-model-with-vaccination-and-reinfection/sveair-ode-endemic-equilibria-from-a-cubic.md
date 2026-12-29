# SVEAIR ODE: endemic equilibria from a cubic

This page is about the ODE model of COVID-19 transmission with susceptible, vaccinated, latent, asymptomatic, symptomatic and recovered classes, leaky vaccination and reinfection. It asks how the endemic equilibria of this model, where the disease is present, are found from the equilibrium force of infection, and how many there are.

**Model.** With $N = S + V + E + A + I + R$ and force of infection $\lambda = \beta(A + \eta I)/N$ (symptomatic cases less infectious by the factor $\eta$),

$$\dot S = r_1\Lambda + c_2V - (k_1 + \lambda)S, \qquad \dot V = r_2\Lambda + c_1S - (k_2 + \phi_1\lambda)V,$$

$$\dot E = \lambda\,(S + \phi_1V + \phi_2R) - k_3E, \qquad \dot A = p\gamma E - k_4A, \qquad \dot I = q\gamma E + a_2\sigma A - k_5I, \qquad \dot R = a_1\sigma A + \theta I - (\mu + \phi_2\lambda)R,$$

where $\beta$ is the transmission rate, $\Lambda$ is the recruitment rate of non-infected individuals and $\mu$ is the natural death rate, a fraction $r_2 = 1 - r_1$ of recruits $\Lambda$ is vaccinated, susceptibles are vaccinated at rate $c_1$ and vaccine protection wanes at rate $c_2$, $\phi_1 = 1 - \epsilon$ for vaccine efficacy $\epsilon$, $\phi_2$ is the relative susceptibility of recovered individuals (reinfection), latents become asymptomatic or symptomatic with probabilities $p, q = 1-p$ at rate $\gamma$, asymptomatic cases recover or develop symptoms with probabilities $a_1, a_2 = 1-a_1$ at rate $\sigma$, symptomatic cases recover at rate $\theta$ and die of disease at rate $\delta$, and $k_1 = c_1 + \mu$, $k_2 = c_2 + \mu$, $k_3 = \mu + \gamma$, $k_4 = \mu + \sigma$, $k_5 = \mu + \delta + \theta$. The set $\{0 < N\le\Lambda/\mu\}$ of nonnegative states is invariant.

**Disease-free state and threshold.** The disease-free equilibrium is $(S_0, V_0, 0, 0, 0, 0)$ with

$$S_0 = \frac{(c_2r_2 + r_1k_2)\Lambda}{k_1k_2 - c_1c_2}, \qquad V_0 = \frac{(k_1r_2 + c_1r_1)\Lambda}{k_1k_2 - c_1c_2}, \qquad S_0 + V_0 = N_0 = \frac\Lambda\mu,$$

and, with $N_1 = S_0 + \phi_1V_0$, the control reproduction number (spectral radius of the next-generation matrix) is

$$\mathcal R_c = \frac{N_1}{N_0}\,\frac{\beta\gamma}{k_3}\Big(\frac{p}{k_4} + \frac{\eta\,(a_2p\sigma + k_4q)}{k_4k_5}\Big).$$

**Equilibrium force of infection and the cubic.** An endemic equilibrium is an equilibrium $(S^*, V^*, E^*, A^*, I^*, R^*)$ with the disease present, and $\lambda^* = \beta(A^* + \eta I^*)/N^*$ is its force of infection. With $k_6 = k_1k_2 - c_1c_2$ and $k_7 = c_2r_2 + r_1k_2$, setting the right-hand sides of the model to zero gives

$$S^* = \frac{r_1\Lambda\phi_1\lambda^* + k_7\Lambda}{\lambda^*(\phi_1\lambda^* + k_2) + k_1\phi_1\lambda^* + k_6}, \qquad V^* = \frac{r_2\Lambda + c_1S^*}{k_2 + \phi_1\lambda^*}, \qquad E^* = \frac{\lambda^*(S^* + \phi_1V^* + \phi_2R^*)}{k_3},$$

$$A^* = \frac{p\gamma E^*}{k_4}, \qquad I^* = \frac{q\gamma E^* + a_2\sigma A^*}{k_5}, \qquad R^* = \frac{a_1\sigma A^* + \theta I^*}{\mu + \phi_2\lambda^*}, \qquad N^* = \frac{\Lambda - \delta I^*}{\mu}.$$

Write $m = k_7 + \phi_1(r_2k_1 + c_1r_1)$, $g = \gamma(qk_4 + a_2\sigma p)/(k_4k_5)$, $c = a_1\sigma p\gamma/k_4 + \theta g$ and $b = \beta\gamma\big(pk_5 + \eta(qk_4 + a_2\sigma p)\big)/(k_4k_5)$, so that $I^* = gE^*$, $R^* = cE^*/(\mu + \phi_2\lambda^*)$ and $\lambda^*N^* = bE^*$. Putting these into the definition of $\lambda^*$ and clearing denominators gives $\lambda^*\,\mathcal P(\lambda^*) = 0$ with the cubic

$$\mathcal P(\lambda) = (\phi_1\lambda + m)(\mu + \phi_2\lambda)(b\mu + \delta g\lambda) - \big(\phi_1\lambda^2 + (k_2 + k_1\phi_1)\lambda + k_6\big)\big(k_3\mu + \phi_2(k_3 - c)\lambda\big).$$

The root $\lambda^* = 0$ gives the disease-free equilibrium. Writing $\mathcal P(\lambda) = \mathcal A_3\lambda^3 + \mathcal A_2\lambda^2 + \mathcal A_1\lambda + \mathcal A_0$, the leading and constant coefficients are

$$\mathcal A_3 = -\phi_1\phi_2\,(k_3 - c - \delta g), \qquad \mathcal A_0 = \mu k_3k_6\,(\mathcal R_c - 1),$$

and $\mathcal A_2$ and $\mathcal A_1$ are the coefficients of $\lambda^2$ and $\lambda$ in the same expansion; their signs depend on the parameter values.

**Proposition.** Assume $\phi_1, \phi_2 > 0$. Endemic equilibria are the positive roots of the cubic $\mathcal P$ in the equilibrium force of infection $\lambda^*$, with $\mathcal A_3 < 0$ and $\mathcal A_0 > 0$ when $\mathcal R_c > 1$. Hence, when $\mathcal R_c > 1$, the number of positive roots counted with multiplicity is odd: there is one endemic equilibrium, or up to three when $\mathcal A_2 > 0 > \mathcal A_1$. For $\mathcal R_c < 1$ the disease-free state can coexist with two endemic equilibria, suggesting a backward bifurcation.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Descartes' rule of signs with parity](../../../../../Algebra/zeros-of-polynomials/descartes-rule-of-signs/exists-sign-variations-eq-roots-count-p.md)
- [The parity of the number of positive roots](../../../../../Algebra/zeros-of-polynomials/descartes-rule-of-signs/even-roots-count-p-pos-iff.md)

## Remarks

The source's claims beyond the statement above.

- The source's printed polynomial (10) has other leading and constant coefficients; the coefficients above follow from its equilibrium system (9).

## Sources

- Hamadjam Abboubakar, Reinhard Racke, Nicolas Schlosser, "ODE and PDE models for COVID-19, with reinfection and vaccination process for Cameroon and Germany", arXiv (2025). Section 2.1 (model (1), disease-free equilibrium (3), $\mathcal R_c$ (5)), Section 2.2 (equilibrium system (8)–(9), polynomial (10)), Proposition 1. <https://doi.org/10.48550/arXiv.2504.21613>. Published version: Discrete and Continuous Dynamical Systems - B 36(0) (2026), 302–334, <https://doi.org/10.3934/dcdsb.2026034>; locators above refer to arXiv:2504.21613v1.
