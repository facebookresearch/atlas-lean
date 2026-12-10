# Invariant attracting region of the SEIAHR model

This page concerns an SEIAHR epidemic model with community and hospital-based transmission. It asks whether the total population stays bounded and which bounded region of nonnegative states captures the solutions.

**Model.** The population is split into susceptible $S$, exposed $E$, symptomatic $I_S$, asymptomatic $I_A$, hospitalized and notified $H$, and recovered $R$, with $N=S+E+I_S+I_A+H+R$. Births occur at rate $\Pi$ and natural deaths at rate $\mu$. Community transmission has rate $\beta_1$. Hospitalized cases transmit at rate $\beta_2$, but only to a fraction $\rho$ of susceptibles. Exposed individuals progress at rate $\sigma$, a fraction $\kappa$ of them becoming symptomatic. Symptomatic cases are hospitalized at rate $\tau$. Recovery rates are $\gamma_1,\gamma_2,\gamma_3$ and the disease death rate in hospital is $\delta$. Then

$$\begin{aligned}
\dot S&=\Pi-\frac{\beta_1S(I_S+I_A)}{N}-\frac{\beta_2\rho SH}{N}-\mu S, &
\dot E&=\frac{\beta_1S(I_S+I_A)}{N}+\frac{\beta_2\rho SH}{N}-(\mu+\sigma)E,\\
\dot I_S&=\kappa\sigma E-(\tau+\mu+\gamma_1)I_S, &
\dot I_A&=(1-\kappa)\sigma E-(\mu+\gamma_2)I_A,\\
\dot H&=\tau I_S-(\gamma_3+\delta+\mu)H, &
\dot R&=\gamma_1I_S+\gamma_2I_A+\gamma_3H-\mu R .
\end{aligned}$$

**Lemma.** Within the nonnegative orthant $\mathbb R_+^6$ of states $(S,E,I_S,I_A,H,R)$, the set $\Omega=\{S+E+I_S+I_A+H+R\le\Pi/\mu\}$ is positively invariant and attracting.

## Expansion

The statement is the boundedness lemma of the source's supplementary analysis.

## Depends on

None.

## Proof depends on

- [Positivity of solutions of the SEIAHR model](positivity-of-solutions-of-the-seiahr-model.md)

## Sources

- T. Sardar, S. Rana, "Effective lockdown and role of hospital-based COVID-19 transmission in some Indian states: An outbreak risk analysis", arXiv:2005.01149 (2020). <https://doi.org/10.48550/arXiv.2005.01149>. Supplementary analysis, section "Positivity and boundedness of the solution for the Model (S1)", Lemma (boundedness).
