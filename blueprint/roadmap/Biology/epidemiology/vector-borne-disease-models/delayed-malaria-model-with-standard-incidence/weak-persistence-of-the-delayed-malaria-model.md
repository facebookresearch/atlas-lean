# Weak persistence of the delayed malaria model

This page concerns a delayed host–vector malaria model with standard incidence when the basic reproduction number exceeds one. It asks whether human infection can fall and stay below a fixed fraction of its endemic level along solutions that start with infected humans, and whether the system is weakly persistent.

**Model.** Let $S_h, I_h$ be susceptible and infected humans and $S_v, I_v$ susceptible and infected mosquitoes, with $N_v = S_v + I_v$. Humans are infected by infected mosquitoes through standard incidence, with an incubation delay $\tau \ge 0$; mosquitoes are infected through mass action:

$$\dot S_h(t) = \beta_h - C_{vh}\frac{I_v(t)}{N_v(t)}S_h(t) - \mu_h S_h(t), \qquad \dot I_h(t) = C_{vh}\frac{I_v(t-\tau)}{N_v(t-\tau)}S_h(t-\tau) - \mu_h I_h(t),$$

$$\dot S_v(t) = \beta_v - C_{hv}I_h(t)S_v(t) - \mu_v S_v(t), \qquad \dot I_v(t) = C_{hv}I_h(t)S_v(t) - \mu_v I_v(t).$$

All parameters are positive: $\beta_h, \beta_v$ are recruitment rates, $\mu_h, \mu_v$ death rates, and $C_{vh}, C_{hv}$ infection rates. Initial data are continuous functions on $[-\tau, 0]$ with values in $[0,\infty)^4$ and $S_v + I_v > 0$.

**Threshold.** The basic reproduction number is

$$R_0 = \sqrt{\frac{C_{vh}C_{hv}\beta_h}{\mu_h^2\mu_v}}.$$

When $R_0 > 1$ the system has a unique endemic equilibrium $E^* = (S_h^*, I_h^*, S_v^*, I_v^*)$, the equilibrium whose four components are all positive; its infected-human component is

$$I_h^* = \frac{\beta_h\mu_v(R_0^2 - 1)}{\beta_h C_{hv} + \mu_v\mu_h R_0^2}.$$

**Weak persistence.** The system is weakly persistent if $\limsup_{t\to\infty} u(t) > 0$ for each of $u = S_h, I_h, S_v, I_v$ and for every solution whose initial data satisfy $I_h(0) > 0$.

**Theorem.** If $R_0 > 1$ and $\theta \in (0,1)$, then $\limsup_{t\to\infty} I_h(t) > \theta I_h^*$ for every solution with $I_h(0) > 0$. Consequently the system is weakly persistent for all $\tau \ge 0$ when $R_0 > 1$.

## Expansion

Weak persistence is proved by contradiction: if $\limsup I_h \le \theta I_h^*$, then eventually $S_v > S_v^*$ and $S_h/N_v$ exceeds its endemic value, which forces $I_h$ to grow and contradicts the bound.

## Sources

- S. Guo, M. He and J.-A. Cui, "Global stability of a time-delayed malaria model with standard incidence rate", arXiv:2210.17251 (2022): Theorem 4.1 and Corollary 4.1 (Section 4). <https://doi.org/10.48550/arXiv.2210.17251>. Published version: Acta Mathematicae Applicatae Sinica, English Series 39(2) (2023), 211–221, <https://doi.org/10.1007/s10255-023-1042-y>; the locator above refers to the arXiv version.
