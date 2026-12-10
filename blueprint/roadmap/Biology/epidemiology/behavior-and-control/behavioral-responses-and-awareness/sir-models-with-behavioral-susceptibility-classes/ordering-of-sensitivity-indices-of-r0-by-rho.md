# Ordering of sensitivity indices of R0 by rho

In an SIR model with two behavioral susceptible classes, this page compares how sensitive the basic reproduction number is to the behavioral mix and to each contact rate, as the fraction of the population in the higher-contact class varies.

**Model.** A population of size $N$ is split into two susceptible classes $S_1$ and $S_2$ with different contact behavior (for example, people who do and do not follow mitigation measures), with transmission rates $\beta_1 > \beta_2 > 0$. Infections are symptomatic ($I_s$) with probability $\lambda$ and asymptomatic ($I_a$) otherwise; asymptomatic cases become symptomatic at rate $\gamma$, and all infected recover at rate $\kappa$ into the class $R$:

$$\begin{aligned}
\dot S_1 &= -\beta_1\tfrac{S_1}{N}(I_a + I_s), \qquad \dot S_2 = -\beta_2\tfrac{S_2}{N}(I_a + I_s),\\
\dot I_s &= \lambda\Big[\beta_1\tfrac{S_1}{N} + \beta_2\tfrac{S_2}{N}\Big]\,(I_a + I_s) + \gamma I_a - \kappa I_s,\\
\dot I_a &= (1-\lambda)\Big[\beta_1\tfrac{S_1}{N} + \beta_2\tfrac{S_2}{N}\Big]\,(I_a + I_s) - (\gamma + \kappa)I_a, \qquad \dot R = \kappa(I_a + I_s).
\end{aligned}$$

Disease-free equilibria are $(\rho N, (1-\rho)N, 0, 0, 0)$, $\rho \in (0,1)$ being the fraction in the higher-contact class. At such an equilibrium the basic reproduction number is $R_0 = \frac{\rho\beta_1 + (1-\rho)\beta_2}{\kappa}$, viewed as a function of $\rho$, $\beta_1$ and $\beta_2$ with $\kappa$ fixed.

**Sensitivity index.** For a quantity $u$ that depends differentiably on a parameter $p$, the *normalized sensitivity index* of $u$ with respect to $p$ is $\Upsilon^u_p = \frac{p}{u}\frac{\partial u}{\partial p}$. Here $u = R_0$ and $p$ is $\rho$, $\beta_1$ or $\beta_2$.

**Theorem.** The normalized sensitivity indices of $R_0$ are ordered by $\rho$: $\Upsilon^{R_0}_\rho < \Upsilon^{R_0}_{\beta_1} < \Upsilon^{R_0}_{\beta_2}$ if $\rho < \frac{\beta_2}{\beta_1+\beta_2}$; $\Upsilon^{R_0}_\rho < \Upsilon^{R_0}_{\beta_2} < \Upsilon^{R_0}_{\beta_1}$ if $\frac{\beta_2}{\beta_1+\beta_2} < \rho < \frac{\beta_2}{\beta_1}$; and $\Upsilon^{R_0}_{\beta_2} < \Upsilon^{R_0}_\rho < \Upsilon^{R_0}_{\beta_1}$ if $\rho > \frac{\beta_2}{\beta_1}$.

## Depends on

- [R0 threshold of a two-class behavioral SIR model](r0-threshold-of-a-two-class-behavioral-sir-model.md)

## Proof depends on

None.

## Expansion

Sensitivity analysis says which lever (behavior mix or either contact rate) matters most in each regime.

## Sources

- Robert F. Allen, Katherine Heller and Matthew A. Pons, "Analysis of SIR Epidemic Models with Sociological Phenomenon", SPORA: A Journal of Biomathematics 8 (2022), <https://doi.org/10.30707/spora8.1.1647886301.837479>; numbering as in arXiv:2207.08999: Theorem 2.7 (Section 2.2).
