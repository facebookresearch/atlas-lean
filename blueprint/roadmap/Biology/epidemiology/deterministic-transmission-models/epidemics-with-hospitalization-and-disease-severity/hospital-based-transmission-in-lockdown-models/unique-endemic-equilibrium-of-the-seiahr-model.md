# Unique endemic equilibrium of the SEIAHR model

This page concerns the endemic equilibria of an SEIAHR epidemic model with community and hospital-based transmission. It asks for which values of the basic reproduction number such equilibria exist and how many there are.

**Model.** The population is split into susceptible $S$, exposed $E$, symptomatic $I_S$, asymptomatic $I_A$, hospitalized and notified $H$, and recovered $R$, with $N=S+E+I_S+I_A+H+R$. Births occur at rate $\Pi$ and natural deaths at rate $\mu$. Community transmission has rate $\beta_1$. Hospitalized cases transmit at rate $\beta_2$, but only to a fraction $\rho$ of susceptibles. Exposed individuals progress at rate $\sigma$, a fraction $\kappa$ of them becoming symptomatic. Symptomatic cases are hospitalized at rate $\tau$. Recovery rates are $\gamma_1,\gamma_2,\gamma_3$ and the disease death rate in hospital is $\delta$. Then

$$\begin{aligned}
\dot S&=\Pi-\frac{\beta_1S(I_S+I_A)}{N}-\frac{\beta_2\rho SH}{N}-\mu S, &
\dot E&=\frac{\beta_1S(I_S+I_A)}{N}+\frac{\beta_2\rho SH}{N}-(\mu+\sigma)E,\\
\dot I_S&=\kappa\sigma E-(\tau+\mu+\gamma_1)I_S, &
\dot I_A&=(1-\kappa)\sigma E-(\mu+\gamma_2)I_A,\\
\dot H&=\tau I_S-(\gamma_3+\delta+\mu)H, &
\dot R&=\gamma_1I_S+\gamma_2I_A+\gamma_3H-\mu R .
\end{aligned}$$

An endemic equilibrium is an equilibrium of this system with $E,I_S,I_A,H>0$. A backward bifurcation would mean that endemic equilibria exist for some $\mathcal R_0<1$ alongside the disease-free equilibrium $(\Pi/\mu,0,0,0,0,0)$. The basic reproduction number is

$$\mathcal R_0=\frac{\beta_1\kappa\sigma}{(\mu+\sigma)(\gamma_1+\mu+\tau)}+\frac{\beta_1(1-\kappa)\sigma}{(\mu+\sigma)(\mu+\gamma_2)}+\frac{\beta_2\,\kappa\,\rho\,\sigma\,\tau}{(\mu+\sigma)(\gamma_1+\mu+\tau)(\delta+\gamma_3+\mu)} .$$

**Theorem.** There is a unique endemic equilibrium when $\mathcal R_0>1$ and none when $\mathcal R_0\le1$, so no backward bifurcation occurs.

## Expansion

The statement is the endemic-equilibrium theorem of the source's supplementary analysis.

## Depends on

- [Community and hospital parts of R0 in SEIAHR](community-and-hospital-parts-of-r0-in-seiahr.md)

## Proof depends on

None.

## Sources

- T. Sardar, S. Rana, "Effective lockdown and role of hospital-based COVID-19 transmission in some Indian states: An outbreak risk analysis", arXiv:2005.01149 (2020). <https://doi.org/10.48550/arXiv.2005.01149>. Supplementary analysis, section on existence of the endemic equilibrium.
