# Extinction probability in stress-structured SIR

This page concerns the stochastic (continuous-time Markov chain) version of the stress-structured SIR model near its disease-free state, after a few infected hosts are introduced. It asks how likely the infection is to die out, given how many normal and how many stressed hosts are infected at the start.

**Setting.** Hosts (for example fish in aquaculture) are susceptible in a normal state $S_N$ or a stressed state $S_S$, entering at rate $\Lambda$, becoming stressed at constant rate $\alpha$ (driven by water quality) and dying at rate $\mu$. Infected hosts $I_N,I_S$ keep the physiological state they were infected in and differ in transmission rates $\beta_N,\beta_S$, recovery rates $\gamma_N,\gamma_S$ and disease mortality $d_N,d_S$; $R$ are recovered. In the continuous-time Markov chain, births occur at rate $\Lambda$, each host dies naturally at rate $\mu$, stress transitions occur at rate $\alpha S_N$, susceptibles of type $N$ and $S$ are infected at rates $\lambda S_N$ and $\lambda S_S$ with force of infection $\lambda=\beta_NI_N+\beta_SI_S$, and infected hosts recover at rates $\gamma_NI_N,\gamma_SI_S$ and die of the disease at rates $d_NI_N,d_SI_S$. Write $\nu_j=\gamma_j+\mu+d_j$ for $j\in\{N,S\}$. At the disease-free equilibrium $S_N^0=\Lambda/(\alpha+\mu)$, $S_S^0=\alpha\Lambda/(\mu(\alpha+\mu))$, and the basic reproduction number is

$$\mathcal R_0=\frac{\beta_NS_N^0}{\nu_N}+\frac{\beta_SS_S^0}{\nu_S}.$$

The variables $\mathbf u=(u_N,u_S)\in[0,1]^2$ are the arguments of the offspring generating functions, one for each infected type.

**Theorem.** In the stochastic (continuous-time Markov chain) version near the disease-free state, the associated two-type branching process is positive, regular and nonsingular, with offspring generating functions

$$f_N(u_N,u_S)=\frac{\beta_NS_N^0u_N^2+\beta_NS_S^0u_Nu_S+\nu_N}{\nu_N+\beta_N(S_N^0+S_S^0)},\qquad f_S(u_N,u_S)=\frac{\beta_SS_S^0u_S^2+\beta_SS_N^0u_Nu_S+\nu_S}{\nu_S+\beta_S(S_N^0+S_S^0)}.$$

Starting from $i_{N0}$ normal and $i_{S0}$ stressed infected hosts, the probability that the infection dies out is $\mathbb P_{\mathrm{ext}}=(u_N^*)^{i_{N0}}(u_S^*)^{i_{S0}}$, where $\mathbf u^*$ is the smallest fixed point of $\mathbf f=(f_N,f_S)$ in $[0,1]^2$. If $\mathcal R_0\le1$ then $\mathbf u^*=(1,1)$ and extinction is certain; if $\mathcal R_0>1$ there is a unique fixed point $\mathbf u^*\in(0,1)^2$ and $\mathbb P_{\mathrm{ext}}<1$.

## Expansion

Each infected host of type $j$ either leaves the infected class (rate $\nu_j$) or infects a susceptible of type $N$ or $S$ in proportion to $S_N^0$ and $S_S^0$, producing a new infected host of the susceptible's type while remaining infected; this gives the quadratic generating functions. The branching process is supercritical exactly when the spectral radius of its mean matrix, which equals $\mathcal R_0$, exceeds $1$. Since stressed hosts typically shed more and recover more slowly ($\beta_S>\beta_N$, $\nu_S<\nu_N$), the paper shows that introducing infection through stressed hosts gives a markedly higher outbreak probability than introduction through normal hosts, even at the same $\mathcal R_0$, which the deterministic threshold does not reveal.

## Sources

- C. Djuikem, J. Arino, "Deterministic and stochastic infection dynamics in a population subject to stress", *Bulletin of Mathematical Biology* 88(6) (2026), 104, Theorem 7, <https://doi.org/10.1007/s11538-026-01671-x> (preprint arXiv:2602.07134).
