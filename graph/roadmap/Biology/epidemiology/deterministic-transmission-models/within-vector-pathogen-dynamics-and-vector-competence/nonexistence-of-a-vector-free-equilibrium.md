# Nonexistence of a vector-free equilibrium

This page concerns the within-vector predator–prey model of dengue, in which susceptible vectors are the prey and the pathogen is the predator. It asks whether the model can have a steady state at which the vectors are absent but the pathogen is present.

**Model.** Let $S_v$ be the susceptible vector population and $P$ the pathogen population, with vector competence $v_c>0$, vector growth rate $\mu_v$, carrying capacity $K$, attack rate $\beta_v$, handling time $E_p$, conversion efficiency $\alpha$ and pathogen inactivation rate $\delta>0$:

$$\frac{dS_v}{dt}=v_c\mu_vS_v\Big(1-\frac{S_v}{v_cK}\Big)-\frac{\beta_vv_cS_vP}{1+\beta_vv_cE_pS_v},\qquad \frac{dP}{dt}=\frac{\alpha\beta_vv_cS_vP}{1+\beta_vv_cE_pS_v}-\delta P .$$

This is a Rosenzweig–MacArthur predator–prey system with the pathogen as predator.

An equilibrium is a point $(S_v^*,P^*)$ at which $dS_v/dt=0$ and $dP/dt=0$ at the same time. A vector-free equilibrium is an equilibrium with $S_v^*=0$ and $P^*\neq0$.

**Theorem.** In this model there is no vector-free equilibrium with positive pathogen.

## Sources

- P. Chathurangika, T. Peiris, L. S. Premadasa, S. S. N. Perera, "Vector Traits Shape Disease Persistence: A Predator Prey Approach to Dengue", *Bulletin of Mathematical Biology* 88(10) (2026), 191, model (2a)–(2b), Theorem 3.2, <https://doi.org/10.1007/s11538-026-01764-7> (preprint arXiv:2511.04276).
