# Maximum of R0 at the extreme commuter ratios

For the SIS model with private and social phases and mass-action incidence in both phases, this page asks at which commuter ratio the basic reproduction number takes its largest value.

**Setting.** A community of constant size $N$ has non-commuters, fraction $1 - p$, who always stay in the **private phase** (their residential district), and commuters, fraction $p \in (0,1)$ (the commuter ratio), who alternate between the private phase and a **social phase** at a central place. Susceptible commuters switch private $\to$ social at rate $m^S_{rc}$ and social $\to$ private at rate $m^S_{cr}$; infective commuters do so at rates $m^I_{rc}$ and $m^I_{cr}$. Cycles last one day, $1/m_{rc} + 1/m_{cr} = 1$ for each class, so $\tau_S = 1/m^S_{cr}$ and $\tau_I = 1/m^I_{cr}$, both in $(0,1)$, are the daily fractions of time that susceptible and infective commuters spend in the social phase. Infection forces are $\Lambda$ in the private phase (complete mixing of non-commuters and private-phase commuters) and $\tilde\Lambda$ in the social phase; recovery at rate $\rho < 1$ per day happens only in the private phase, and recovered individuals are susceptible again. At the disease-free equilibrium there are $\bar S_0^* = (1-p)N$ susceptible non-commuters, $S_0^* = (1 - \tau_S)pN$ susceptible commuters in the private phase and $\tilde S_0^* = \tau_S pN$ in the social phase; $\lambda_0^*$ and $\tilde\lambda_0^*$ are the derivatives of $\Lambda$ and $\tilde\Lambda$ with respect to infectives there. By [R0 and its threshold in the two-phase SIS model](r0-and-its-threshold-in-the-two-phase-sis-model.md), the basic reproduction number is

$$\mathcal{R}_0 = \tfrac12\Big(a + d + \sqrt{(a - d)^2 + 4e}\Big),\qquad a = \frac{\lambda_0^*(\bar S_0^* + S_0^*)}{\rho},\quad d = \frac{\rho + m^I_{rc}}{\rho}\cdot\frac{\tilde\lambda_0^*\tilde S_0^*}{m^I_{cr}},\quad e = \frac{m^I_{rc}}{\rho}\cdot\frac{\lambda_0^* S_0^*}{\rho}\cdot\frac{\tilde\lambda_0^*\tilde S_0^*}{m^I_{cr}}.$$

Its values at $p = 0$ and $p = 1$ are its limits as $p \to 0+$ and $p \to 1-$.

**Mass-action incidence.** In both phases the infection force is of mass-action type. The contact rate is $\kappa$ times the number of individuals in the private phase and $K$ times the number in the social phase, with positive contact coefficients $\kappa$ and $K$. With $\beta$ the probability of infection per contact, $\lambda_0^* = \beta\kappa$ and $\tilde\lambda_0^* = \beta K$.

**Theorem.** For mass-action incidence in both phases, take $\mathcal{R}_0$ as a function of the commuter ratio $p$; its maximum over $p \in [0,1]$ is attained at $p = 0$ or $p = 1$. It is attained at $p = 0$ if $\Big(\frac{1}{1-\tau_I} + \tau_S\rho\Big)\tau_I\frac{K}{\kappa} < 1$, and at $p = 1$ if $\Big(\frac{1}{1-\tau_I} + \tau_S\rho\Big)\tau_I\frac{K}{\kappa} > 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [R0 and its threshold in the two-phase SIS model](r0-and-its-threshold-in-the-two-phase-sis-model.md)

## Proof depends on

- [R0 and its threshold in the two-phase SIS model](r0-and-its-threshold-in-the-two-phase-sis-model.md)

## Sources

- H. Seno, "An SIS model for the epidemic dynamics with two phases of the human day-to-day activity", Journal of Mathematical Biology (2020), Theorem 3, <https://doi.org/10.1007/s00285-020-01491-0>, PMCID PMC7139907.
