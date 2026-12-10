# Threshold of the human-snail schistosomiasis cycle

**Model.** Humans are susceptible $S_H$ or infected $I_B$; snails are susceptible $S_S$ or infected $I_S$; free-living larvae are miracidia $M$ (shed by humans, infect snails) and cercariae $P$ (shed by snails, infect humans). With recruitment $\Lambda_H, \Lambda_S$, natural mortalities $\mu_H, \mu_S, \mu_M, \mu_P$, disease-induced mortalities $d_B, d_S$, treatment (recovery) rate $\omega$, and saturating forces of infection

$$\lambda_P = \frac{\beta_P P}{P_0 + \epsilon P}, \qquad \lambda_M = \frac{\beta_M M}{M_0 + \epsilon M},$$

the schistosomiasis-only system is

$$\begin{aligned}
S_H' &= \Lambda_H + \omega I_B - (\lambda_P + \mu_H) S_H, & I_B' &= \lambda_P S_H - (\mu_H + \omega + d_B) I_B,\\
M' &= N_E \gamma\, I_B - \mu_M M, & P' &= \theta I_S - \mu_P P,\\
S_S' &= \Lambda_S - (\lambda_M + \mu_S) S_S, & I_S' &= \lambda_M S_S - (\mu_S + d_S) I_S,
\end{aligned}$$

with all parameters positive ($N_E \gamma$ is the effective miracidial output per infected human, $\theta$ the cercarial output per infected snail). The disease-free equilibrium is $(\Lambda_H/\mu_H, 0, 0, \Lambda_S/\mu_S, 0, 0)$. The feasible region is the set of nonnegative states with $S_H + I_B \le \Lambda_H/\mu_H$, $S_S + I_S \le \Lambda_S/\mu_S$, $M \le N_E\gamma\Lambda_H/(\mu_M\mu_H)$ and $P \le \theta\Lambda_S/(\mu_P\mu_S)$.

**Threshold.** Define

$$\mathcal R_H = \frac{\beta_P N_E \gamma \Lambda_H}{\mu_M \mu_H P_0 (\mu_H + \omega + d_B)}, \qquad \mathcal R_S = \frac{\beta_M \theta \Lambda_S}{\mu_P \mu_S M_0 (\mu_S + d_S)}, \qquad \mathcal R_B = \sqrt{\mathcal R_H \mathcal R_S} .$$

**Theorem.** The disease-free equilibrium is locally asymptotically stable relative to nonnegative initial states if $\mathcal R_B < 1$, and is not Lyapunov stable relative to nonnegative initial states if $\mathcal R_B > 1$. Moreover it is globally asymptotically stable on the feasible region, including its boundary, whenever $\mathcal R_B < 1$. Treatment lowers the threshold: the elasticity is $\frac{\omega}{\mathcal R_B}\frac{\partial \mathcal R_B}{\partial \omega} = -\frac{\omega}{2(\mu_H + \omega + d_B)} < 0$.

## Sources

- S. Mushayabasa, C. P. Bhunu, "Modeling schistosomiasis and HIV/AIDS codynamics", Computational and Mathematical Methods in Medicine (2011) 846174, Sections 3.2–3.3, Equations (24)-(29), (31), Theorems 3-5, <https://doi.org/10.1155/2011/846174>, PMCID PMC3042740.
