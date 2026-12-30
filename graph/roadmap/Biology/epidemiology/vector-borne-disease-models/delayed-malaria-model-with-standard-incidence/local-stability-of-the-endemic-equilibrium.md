# Local stability of the endemic equilibrium

This page concerns a delayed host–vector malaria model in which infected mosquitoes infect humans through standard incidence after an incubation delay. It asks whether the endemic equilibrium, which exists when the basic reproduction number exceeds one, is locally asymptotically stable for every delay.

**Model.** Let $S_h, I_h$ be susceptible and infected humans and $S_v, I_v$ susceptible and infected mosquitoes, with $N_v = S_v + I_v$. Humans are infected by infected mosquitoes through standard incidence, with an incubation delay $\tau \ge 0$; mosquitoes are infected through mass action:

$$\dot S_h(t) = \beta_h - C_{vh}\frac{I_v(t)}{N_v(t)}S_h(t) - \mu_h S_h(t), \qquad \dot I_h(t) = C_{vh}\frac{I_v(t-\tau)}{N_v(t-\tau)}S_h(t-\tau) - \mu_h I_h(t),$$

$$\dot S_v(t) = \beta_v - C_{hv}I_h(t)S_v(t) - \mu_v S_v(t), \qquad \dot I_v(t) = C_{hv}I_h(t)S_v(t) - \mu_v I_v(t).$$

All parameters are positive: $\beta_h, \beta_v$ are recruitment rates, $\mu_h, \mu_v$ death rates, and $C_{vh}, C_{hv}$ infection rates. Initial data are continuous functions on $[-\tau, 0]$ with values in $[0,\infty)^4$ and $S_v + I_v > 0$.

**Threshold.** The basic reproduction number is

$$R_0 = \sqrt{\frac{C_{vh}C_{hv}\beta_h}{\mu_h^2\mu_v}}.$$

When $R_0 > 1$ the system has a unique endemic equilibrium $E^* = (S_h^*, I_h^*, S_v^*, I_v^*)$, the equilibrium whose four components are all positive.

**Theorem.** For every $\tau \ge 0$: if $R_0 > 1$, then $E^*$ is locally asymptotically stable.

## Remarks

The source's claims beyond the statement above. In contrast with many delayed host–vector models, the incubation delay does not enter $R_0$ and cannot destabilize either equilibrium (Guo–He–Cui, Theorems 3.1 and 3.2 (Section 3)).

## Sources

- S. Guo, M. He and J.-A. Cui, "Global stability of a time-delayed malaria model with standard incidence rate", arXiv:2210.17251 (2022): model (Section 2); Lemma 3.1, Theorems 3.1 and 3.2 (Section 3). <https://doi.org/10.48550/arXiv.2210.17251>. Published version: Acta Mathematicae Applicatae Sinica, English Series 39(2) (2023), 211–221, <https://doi.org/10.1007/s10255-023-1042-y>; the locator above refers to the arXiv version.
