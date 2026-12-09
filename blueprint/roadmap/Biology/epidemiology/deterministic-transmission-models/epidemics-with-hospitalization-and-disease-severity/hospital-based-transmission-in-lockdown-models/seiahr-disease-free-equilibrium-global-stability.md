# SEIAHR disease-free equilibrium, global stability

This page concerns the disease-free equilibrium of an SEIAHR epidemic model with community and hospital-based transmission. It asks when every solution in the model's bounded region of nonnegative states tends to that equilibrium.

**Model.** The population is split into susceptible $S$, exposed $E$, symptomatic $I_S$, asymptomatic $I_A$, hospitalized and notified $H$, and recovered $R$, with $N=S+E+I_S+I_A+H+R$. Births occur at rate $\Pi$ and natural deaths at rate $\mu$. Community transmission has rate $\beta_1$. Hospitalized cases transmit at rate $\beta_2$, but only to a fraction $\rho$ of susceptibles. Exposed individuals progress at rate $\sigma$, a fraction $\kappa$ of them becoming symptomatic. Symptomatic cases are hospitalized at rate $\tau$. Recovery rates are $\gamma_1,\gamma_2,\gamma_3$ and the disease death rate in hospital is $\delta$. Then

$$\begin{aligned}
\dot S&=\Pi-\frac{\beta_1S(I_S+I_A)}{N}-\frac{\beta_2\rho SH}{N}-\mu S, &
\dot E&=\frac{\beta_1S(I_S+I_A)}{N}+\frac{\beta_2\rho SH}{N}-(\mu+\sigma)E,\\
\dot I_S&=\kappa\sigma E-(\tau+\mu+\gamma_1)I_S, &
\dot I_A&=(1-\kappa)\sigma E-(\mu+\gamma_2)I_A,\\
\dot H&=\tau I_S-(\gamma_3+\delta+\mu)H, &
\dot R&=\gamma_1I_S+\gamma_2I_A+\gamma_3H-\mu R .
\end{aligned}$$

Let $\Omega=\{(S,E,I_S,I_A,H,R)\in\mathbb R_+^6:S+E+I_S+I_A+H+R\le\Pi/\mu\}$. The disease-free equilibrium is $\varepsilon_0=(\Pi/\mu,0,0,0,0,0)$, and the basic reproduction number is

$$\mathcal R_0=\frac{\beta_1\kappa\sigma}{(\mu+\sigma)(\gamma_1+\mu+\tau)}+\frac{\beta_1(1-\kappa)\sigma}{(\mu+\sigma)(\mu+\gamma_2)}+\frac{\beta_2\,\kappa\,\rho\,\sigma\,\tau}{(\mu+\sigma)(\gamma_1+\mu+\tau)(\delta+\gamma_3+\mu)} .$$

**Theorem.** The disease-free equilibrium is globally asymptotically stable in $\Omega$ whenever $\mathcal R_0<1$.

## Expansion

Global stability for $\mathcal R_0<1$ uses the Castillo-Chavez decomposition. Split the system into uninfected states $X=(S,R)$ and infected states $I=(E,I_S,I_A,H)$, with $\dot X=T(X,I)$, $\dot I=G(X,I)$ and $G(X,0)=0$. Then check that $X^*$ is globally stable for $\dot X=T(X,0)$, and that $G(X,I)=BI-\hat G(X,I)$ with $\hat G\ge0$ on $\Omega$, because $S/N\le1$.

The statement is the DFE stability theorem of the source's supplementary analysis.

## Depends on

- [Community and hospital parts of R0 in SEIAHR](community-and-hospital-parts-of-r0-in-seiahr.md)
- [Invariant attracting region of the SEIAHR model](invariant-attracting-region-of-the-seiahr-model.md)

## Proof depends on

- [Threshold theorem, stability half, conditional decay form](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/global-solution-decay-of-r0-lt-one.md)
- [SEIAHR disease-free equilibrium, local stability](seiahr-disease-free-equilibrium-local-stability.md)

## Sources

- T. Sardar, S. Rana, "Effective lockdown and role of hospital-based COVID-19 transmission in some Indian states: An outbreak risk analysis", arXiv:2005.01149 (2020). <https://doi.org/10.48550/arXiv.2005.01149>. Supplementary analysis, Theorem on global asymptotic stability of the DFE in $\Omega$.
