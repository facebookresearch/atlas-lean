# Critical high-contact fraction for stability

In an SIR model with two behavioral susceptible classes, this page asks which fractions of the population in the higher-contact class keep the disease-free equilibrium linearly stable, when the lower contact rate is below both the higher one and the recovery rate.

**Model.** A population of size $N$ is split into two susceptible classes $S_1$ and $S_2$ with different contact behavior (for example, people who do and do not follow mitigation measures), with transmission rates $\beta_1 > \beta_2 > 0$. Infections are symptomatic ($I_s$) with probability $\lambda$ and asymptomatic ($I_a$) otherwise; asymptomatic cases become symptomatic at rate $\gamma$, and all infected recover at rate $\kappa$ into the class $R$:

$$\begin{aligned}
\dot S_1 &= -\beta_1\tfrac{S_1}{N}(I_a + I_s), \qquad \dot S_2 = -\beta_2\tfrac{S_2}{N}(I_a + I_s),\\
\dot I_s &= \lambda\Big[\beta_1\tfrac{S_1}{N} + \beta_2\tfrac{S_2}{N}\Big]\,(I_a + I_s) + \gamma I_a - \kappa I_s,\\
\dot I_a &= (1-\lambda)\Big[\beta_1\tfrac{S_1}{N} + \beta_2\tfrac{S_2}{N}\Big]\,(I_a + I_s) - (\gamma + \kappa)I_a, \qquad \dot R = \kappa(I_a + I_s).
\end{aligned}$$

Disease-free equilibria are $(\rho N, (1-\rho)N, 0, 0, 0)$, $\rho \in (0,1)$ being the fraction in the higher-contact class.

**Linearization.** Write $B_\rho = \rho\beta_1 + (1-\rho)\beta_2$. The Jacobian of the linearized infected subsystem $(I_s, I_a)$ at $(\rho N, (1-\rho)N, 0, 0, 0)$ is

$$J = \begin{pmatrix} \lambda B_\rho - \kappa & \lambda B_\rho + \gamma \\ (1-\lambda)B_\rho & (1-\lambda)B_\rho - (\gamma+\kappa) \end{pmatrix};$$

a matrix is *Hurwitz* when all its eigenvalues have negative real part. The disease-free equilibrium is called *linearly stable* when this Jacobian is Hurwitz and *linearly unstable* when it has an eigenvalue with positive real part.

**Theorem.** Consider the disease-free equilibrium $(\rho N, (1-\rho)N, 0, 0, 0)$. If $\beta_2 < \min\{\beta_1, \kappa\}$, it is linearly stable exactly when $\rho < (\kappa - \beta_2)/(\beta_1 - \beta_2)$.

## Depends on

None.

## Proof depends on

- [R0 threshold of a two-class behavioral SIR model](r0-threshold-of-a-two-class-behavioral-sir-model.md)

## Expansion

The threshold is linear in the behavioral mix $\rho$, so the critical compliance level is the point where the averaged contact rate equals the recovery rate.

## Sources

- Robert F. Allen, Katherine Heller and Matthew A. Pons, "Analysis of SIR Epidemic Models with Sociological Phenomenon", SPORA: A Journal of Biomathematics 8 (2022), <https://doi.org/10.30707/spora8.1.1647886301.837479>; numbering as in arXiv:2207.08999: Theorem 2.3.
