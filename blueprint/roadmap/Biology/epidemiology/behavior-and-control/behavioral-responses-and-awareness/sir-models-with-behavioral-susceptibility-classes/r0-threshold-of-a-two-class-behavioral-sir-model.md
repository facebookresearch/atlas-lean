# R0 threshold of a two-class behavioral SIR model

This page computes the basic reproduction number of an SIR model whose susceptibles split into two behavioral classes with different contact rates, and asks when the infected subsystem, linearized at a disease-free equilibrium, is stable.

**Model.** A population of size $N$ is split into two susceptible classes $S_1$ and $S_2$ with different contact behavior (for example, people who do and do not follow mitigation measures), with transmission rates $\beta_1 > \beta_2 > 0$. Infections are symptomatic ($I_s$) with probability $\lambda$ and asymptomatic ($I_a$) otherwise; asymptomatic cases become symptomatic at rate $\gamma$, and all infected recover at rate $\kappa$ into the class $R$:

$$\begin{aligned}
\dot S_1 &= -\beta_1\tfrac{S_1}{N}(I_a + I_s), \qquad \dot S_2 = -\beta_2\tfrac{S_2}{N}(I_a + I_s),\\
\dot I_s &= \lambda\Big[\beta_1\tfrac{S_1}{N} + \beta_2\tfrac{S_2}{N}\Big]\,(I_a + I_s) + \gamma I_a - \kappa I_s,\\
\dot I_a &= (1-\lambda)\Big[\beta_1\tfrac{S_1}{N} + \beta_2\tfrac{S_2}{N}\Big]\,(I_a + I_s) - (\gamma + \kappa)I_a, \qquad \dot R = \kappa(I_a + I_s).
\end{aligned}$$

Disease-free equilibria are $(\rho N, (1-\rho)N, 0, 0, 0)$, $\rho \in (0,1)$ being the fraction in the higher-contact class.

**Linearization.** Write $B_\rho = \rho\beta_1 + (1-\rho)\beta_2$. The Jacobian of the linearized infected subsystem $(I_s, I_a)$ at $(\rho N, (1-\rho)N, 0, 0, 0)$ is

$$J = \begin{pmatrix} \lambda B_\rho - \kappa & \lambda B_\rho + \gamma \\ (1-\lambda)B_\rho & (1-\lambda)B_\rho - (\gamma+\kappa) \end{pmatrix};$$

a matrix is *Hurwitz* when all its eigenvalues have negative real part. The basic reproduction number $R_0$ is the spectral radius of the next-generation matrix $K = -T\Sigma^{-1}$, where $J = T + \Sigma$ splits the Jacobian into the new-infection matrix $T = B_\rho\begin{pmatrix} \lambda & \lambda \\ 1-\lambda & 1-\lambda \end{pmatrix}$ and the transition matrix $\Sigma = \begin{pmatrix} -\kappa & \gamma \\ 0 & -(\gamma+\kappa) \end{pmatrix}$.

**Theorem.** The basic reproduction number at such an equilibrium is $R_0 = \frac{\rho\beta_1 + (1-\rho)\beta_2}{\kappa}$, and the Jacobian of the linearized infected subsystem $(I_s, I_a)$ at $(\rho N, (1-\rho)N, 0, 0, 0)$ is Hurwitz if and only if $\rho\beta_1 + (1-\rho)\beta_2 < \kappa$, i.e. $R_0 < 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Expansion

Every infected individual, symptomatic or not, recovers at the same rate $\kappa$ and transmits at the population-averaged rate $B_\rho = \rho\beta_1 + (1-\rho)\beta_2$; the transition from asymptomatic to symptomatic only relabels infecteds. The next-generation matrix therefore has spectral radius $B_\rho/\kappa$, independent of $\lambda$ and $\gamma$.

## Sources

- Robert F. Allen, Katherine Heller and Matthew A. Pons, "Analysis of SIR Epidemic Models with Sociological Phenomenon", SPORA: A Journal of Biomathematics 8 (2022), <https://doi.org/10.30707/spora8.1.1647886301.837479>; numbering as in arXiv:2207.08999: Theorem 2.1.
