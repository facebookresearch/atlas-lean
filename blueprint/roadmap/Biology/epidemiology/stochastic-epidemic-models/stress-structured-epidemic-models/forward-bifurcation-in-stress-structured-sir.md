# Forward bifurcation in stress-structured SIR

This page concerns the deterministic stress-structured SIR model with a constant stress rate, in which susceptible hosts pass from a normal to a stressed state. It asks how the disease-free and endemic equilibria and their stability change as the basic reproduction number $\mathcal R_0$ crosses $1$.

**Setting.** Hosts (for example fish in aquaculture) are susceptible in a normal state $S_N$ or a stressed state $S_S$, entering at rate $\Lambda$, becoming stressed at rate $\alpha$ (driven by water quality) and dying at rate $\mu$. Infected hosts $I_N,I_S$ keep the physiological state they were infected in and differ in transmission rates $\beta_N,\beta_S$, recovery rates $\gamma_N,\gamma_S$ and disease mortality $d_N,d_S$; $R$ are recovered. With constant stress rate,

$$\begin{aligned}\dot S_N&=\Lambda-(\alpha+\lambda+\mu)S_N,&\dot S_S&=\alpha S_N-(\lambda+\mu)S_S,\\ \dot I_N&=\lambda S_N-\nu_NI_N,&\dot I_S&=\lambda S_S-\nu_SI_S,\qquad \dot R=\gamma_NI_N+\gamma_SI_S-\mu R,\end{aligned}$$

with force of infection $\lambda=\beta_NI_N+\beta_SI_S$ and $\nu_j=\gamma_j+\mu+d_j$. At the disease-free equilibrium $S_N^0=\Lambda/(\alpha+\mu)$, $S_S^0=\alpha\Lambda/(\mu(\alpha+\mu))$, and the next-generation method gives

$$\mathcal R_0=\mathcal R_{01}+\mathcal R_{02}=\frac{\beta_NS_N^0}{\nu_N}+\frac{\beta_SS_S^0}{\nu_S}.$$

The biologically feasible region is the set $\Omega$ of nonnegative states $(S_N,S_S,I_N,I_S,R)$ whose total population $S_N+S_S+I_N+I_S+R$ is at most $\Lambda/\mu$.

**Proposition.** In the biologically feasible region the system undergoes a forward transcritical bifurcation at $\mathcal R_0=1$: for $\mathcal R_0<1$ the disease-free equilibrium is globally asymptotically stable, and for $\mathcal R_0>1$ it is unstable and a unique endemic equilibrium appears (no backward bifurcation).

## Sources

- C. Djuikem, J. Arino, "Deterministic and stochastic infection dynamics in a population subject to stress", *Bulletin of Mathematical Biology* 88(6) (2026), 104, Proposition 3, <https://doi.org/10.1007/s11538-026-01671-x> (preprint arXiv:2602.07134).
