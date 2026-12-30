# Positivity of vector–pathogen model solutions

This page concerns the within-vector predator–prey model of dengue, in which susceptible vectors are the prey and the pathogen is the predator. It asks whether a solution that starts with positive vector and pathogen populations can leave the positive quadrant.

**Model.** Let $S_v$ be the susceptible vector population and $P$ the pathogen population, with vector competence $v_c>0$, vector growth rate $\mu_v$, carrying capacity $K$, attack rate $\beta_v$, handling time $E_p$, conversion efficiency $\alpha$ and pathogen inactivation rate $\delta$:

$$\frac{dS_v}{dt}=v_c\mu_vS_v\Big(1-\frac{S_v}{v_cK}\Big)-\frac{\beta_vv_cS_vP}{1+\beta_vv_cE_pS_v},\qquad \frac{dP}{dt}=\frac{\alpha\beta_vv_cS_vP}{1+\beta_vv_cE_pS_v}-\delta P .$$

This is a Rosenzweig–MacArthur predator–prey system with the pathogen as predator.

**Theorem.** Solutions with $S_v(0),P(0)>0$ stay positive for all $t>0$.

## Sources

- P. Chathurangika, T. Peiris, L. S. Premadasa, S. S. N. Perera, "Vector Traits Shape Disease Persistence: A Predator Prey Approach to Dengue", *Bulletin of Mathematical Biology* 88(10) (2026), 191, model (2a)–(2b), Theorem 3.1, <https://doi.org/10.1007/s11538-026-01764-7> (preprint arXiv:2511.04276).
