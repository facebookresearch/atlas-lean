# Community and hospital parts of R0 in SEIAHR

This page concerns the basic reproduction number of an SEIAHR epidemic model with community and hospital-based transmission and with a lockdown class. It asks how that number splits into contributions from community contacts and from hospital contacts, and whether lockdown changes it.

**Model.** The population is split into susceptible $S$, exposed $E$, symptomatic $I_S$, asymptomatic $I_A$, hospitalized and notified $H$, and recovered $R$, with $N=S+E+I_S+I_A+H+R$. Births occur at rate $\Pi$ and natural deaths at rate $\mu$. Community transmission has rate $\beta_1$. Hospitalized cases transmit at rate $\beta_2$, but only to a fraction $\rho$ of susceptibles. Exposed individuals progress at rate $\sigma$, a fraction $\kappa$ of them becoming symptomatic. Symptomatic cases are hospitalized at rate $\tau$. Recovery rates are $\gamma_1,\gamma_2,\gamma_3$ and the disease death rate in hospital is $\delta$. Then

$$\begin{aligned}
\dot S&=\Pi-\frac{\beta_1S(I_S+I_A)}{N}-\frac{\beta_2\rho SH}{N}-\mu S, &
\dot E&=\frac{\beta_1S(I_S+I_A)}{N}+\frac{\beta_2\rho SH}{N}-(\mu+\sigma)E,\\
\dot I_S&=\kappa\sigma E-(\tau+\mu+\gamma_1)I_S, &
\dot I_A&=(1-\kappa)\sigma E-(\mu+\gamma_2)I_A,\\
\dot H&=\tau I_S-(\gamma_3+\delta+\mu)H, &
\dot R&=\gamma_1I_S+\gamma_2I_A+\gamma_3H-\mu R .
\end{aligned}$$

Lockdown is modeled by a class $L$: susceptibles enter it at rate $l$ and return at rate $\omega$. Locked-down individuals do not mix, so all incidence terms use $N-L$ in place of $N$, where with lockdown $N$ also counts $L$.

The basic reproduction number $\mathcal R_0$ is the spectral radius $r(FV^{-1})$ of the next-generation matrix at the disease-free equilibrium $(\Pi/\mu,0,0,0,0,0)$. Here, for the infected compartments $(E,I_S,I_A,H)$, the matrix $F$ collects new infections and $V$ the transitions:

$$F=\begin{pmatrix}0&\beta_1&\beta_1&\rho\beta_2\\0&0&0&0\\0&0&0&0\\0&0&0&0\end{pmatrix},\qquad V=\begin{pmatrix}\mu+\sigma&0&0&0\\-\kappa\sigma&\tau+\mu+\gamma_1&0&0\\-(1-\kappa)\sigma&0&\mu+\gamma_2&0\\0&-\tau&0&\delta+\mu+\gamma_3\end{pmatrix}.$$

**Theorem.** The basic reproduction number is $\mathcal R_0=\mathcal R_C+\mathcal R_H$, with community part

$$\mathcal R_C=\frac{\beta_1\kappa\sigma}{(\mu+\sigma)(\gamma_1+\mu+\tau)}+\frac{\beta_1(1-\kappa)\sigma}{(\mu+\sigma)(\mu+\gamma_2)}$$

and hospital part

$$\mathcal R_H=\frac{\beta_2\,\kappa\,\rho\,\sigma\,\tau}{(\mu+\sigma)(\gamma_1+\mu+\tau)(\delta+\gamma_3+\mu)} .$$

Because the lockdown class does not mix, $\mathcal R_0$ is the same with and without lockdown. Lockdown reduces case counts by depleting $S$, not by changing $\mathcal R_0$.

## Expansion

In the next-generation construction the infected compartments are $(E,I_S,I_A,H)$ and new infections enter only $E$. Then $FV^{-1}$ has rank one, and $\mathcal R_0$ is the sum, over the three infectious routes, of (probability of reaching the stage) $\times$ (transmission rate) $\times$ (mean time in the stage). The factor $\sigma/(\mu+\sigma)$ is the probability of leaving $E$ alive. The fraction $\kappa$ of these become symptomatic, and $\tau/(\tau+\mu+\gamma_1)$ of symptomatic cases reach hospital, where they stay for mean time $1/(\delta+\gamma_3+\mu)$ and transmit at rate $\beta_2\rho$. Fitting the model to state-level notified cases separates $\mathcal R_H$ from $\mathcal R_C$, which identifies the hospital transmission rate $\beta_2$ and the hospital contact fraction $\rho$ as controllable drivers of outbreak risk.

The statement is the source's main-text $\mathcal R_0$ decomposition.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Sardar, S. Rana, "Effective lockdown and role of hospital-based COVID-19 transmission in some Indian states: An outbreak risk analysis", arXiv:2005.01149 (2020). <https://doi.org/10.48550/arXiv.2005.01149>. Main text, Methods, equations for $R_0$, $R_C$ and $R_H$; supplementary section "Local stability of disease-free equilibrium (DFE)" for $R_0=\rho(FV^{-1})$.
