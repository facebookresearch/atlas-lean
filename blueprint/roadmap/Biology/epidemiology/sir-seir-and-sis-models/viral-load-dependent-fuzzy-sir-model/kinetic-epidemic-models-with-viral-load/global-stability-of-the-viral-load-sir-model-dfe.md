# Global stability of the viral-load SIR model DFE

This page is about the macroscopic SIR-like model with viral-load-dependent isolation, which comes from a kinetic model that tracks the viral load of each individual. It answers the question of when every solution in the biologically meaningful region tends to the disease-free equilibrium.

**Model.** Each agent carries a compartment label and a viral load $v\in[0,1]$, a normalized measure in which $v=1$ is the maximum observable value. Susceptibles ($S$) have $v=0$. A contact with an infectious agent, at frequency $\lambda_\beta$, infects with probability $\nu_\beta$ and sets $v=v_0$. Infected agents move first through a stage $I_1$ in which the viral load grows, $v\mapsto v+\nu_1(1-v)$ at rate $\lambda_\gamma$, then through a stage $I_2$ in which it decays, $v\mapsto(1-\nu_2)v$. Here $\nu_1\in[0,1]$ is the factor of viral-load increase, which is also the probability of passing from $I_1$ to $I_2$. Likewise $\nu_2\in[0,1]$ is the factor of viral-load decay, which is also the probability of recovering from $I_2$. Infectious agents are isolated (classes $H_1,H_2$) with a probability proportional to their viral load, $\alpha_H(v)=\alpha v$ with a constant $\alpha\in[0,1]$. The testing frequency is proportional to infectious prevalence, $\lambda_\alpha\rho_{I_j}$ with a constant $\lambda_\alpha\ge0$. There are births at rate $\lambda_bb$, with birth frequency $\lambda_b$ and a non-negative constant $b$. Natural deaths occur at rate $\lambda_\mu\mu$, with death frequency $\lambda_\mu$ and death probability $\mu\in[0,1]$. Let $f_j(t,v)$ be the distribution of the viral load of the agents in compartment $j$. Taking the zeroth moments $\rho_j=\int f_j\,dv$ (densities) and first moments $n_j=\int vf_j\,dv$ (viral-load mass) of the kinetic equations brings in the next moment $\int v^{n+1}f_j\,dv$. So the source closes the system with the monokinetic closure (13), $f_j(t,v)=\rho_j(t)\,\delta\big(v-n_j(t)/\rho_j(t)\big)$, in which all agents of a compartment share one viral load. The closed equations for $\rho_S,\rho_{I_1},\rho_{I_2},n_{I_1},n_{I_2}$ do not involve the other compartments. They form the system (19)

$$\begin{aligned}
\dot\rho_S&=\lambda_bb-\lambda_\beta\nu_\beta\rho_S(\rho_{I_1}+\rho_{I_2})-\lambda_\mu\mu\rho_S,\\
\dot\rho_{I_1}&=\lambda_\beta\nu_\beta\rho_S(\rho_{I_1}+\rho_{I_2})-\lambda_\alpha\alpha\rho_{I_1}n_{I_1}-(\lambda_\gamma\nu_1+\lambda_\mu\mu)\rho_{I_1},\\
\dot\rho_{I_2}&=\lambda_\gamma\nu_1\rho_{I_1}-\lambda_\alpha\alpha\rho_{I_2}n_{I_2}-(\lambda_\gamma\nu_2+\lambda_\mu\mu)\rho_{I_2},\\
\dot n_{I_1}&=\lambda_\beta\nu_\beta v_0\rho_S(\rho_{I_1}+\rho_{I_2})-\lambda_\alpha\alpha n_{I_1}^2-\lambda_\gamma\nu_1\big(n_{I_1}+(\nu_1-1)(\rho_{I_1}-n_{I_1})\big)-\lambda_\mu\mu n_{I_1},\\
\dot n_{I_2}&=\lambda_\gamma\nu_1\big(n_{I_1}+\nu_1(\rho_{I_1}-n_{I_1})\big)-\lambda_\alpha\alpha n_{I_2}^2-\lambda_\gamma\nu_2(2-\nu_2)n_{I_2}-\lambda_\mu\mu n_{I_2}.
\end{aligned}$$

In the $n$-equations (19d)-(19e) isolation acts quadratically, through the terms $-\lambda_\alpha\alpha n_{I_j}^2$. The region $\mathcal D$ where $\rho_S+\rho_{I_1}+\rho_{I_2}\le\lambda_bb/(\lambda_\mu\mu)$ and $n_{I_j}\le\rho_{I_j}$ is positively invariant.

**Theorem.** Let

$$\mathcal R_0=\lambda_\beta\nu_\beta\,\frac{\lambda_bb}{\lambda_\mu\mu}\,\frac{\lambda_\gamma\nu_1+\lambda_\gamma\nu_2+\lambda_\mu\mu}{(\lambda_\gamma\nu_1+\lambda_\mu\mu)(\lambda_\gamma\nu_2+\lambda_\mu\mu)} .$$

The unique disease-free equilibrium $\big(\frac{\lambda_bb}{\lambda_\mu\mu},0,0,0,0\big)$ of the system (19) is globally asymptotically stable in $\mathcal D$ if $\mathcal R_0<1$.

## Expansion

Global stability uses the linear Lyapunov function

$$\mathcal L=\frac{\lambda_\gamma\nu_1+\lambda_\gamma\nu_2+\lambda_\mu\mu}{\lambda_\gamma\nu_1+\lambda_\mu\mu}\,\rho_{I_1}+\rho_{I_2} .$$

Using $\rho_S\le\lambda_bb/(\lambda_\mu\mu)$ in $\mathcal D$ and dropping the nonpositive isolation terms gives $\dot{\mathcal L}\le(\lambda_\gamma\nu_2+\lambda_\mu\mu)(\mathcal R_0-1)(\rho_{I_1}+\rho_{I_2})$.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lasalle-s-invariance-principle/lasalle-invariant.md)
- [Threshold theorem, stability half, conditional decay form](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/global-solution-decay-of-r0-lt-one.md)
- [Local stability of the viral-load SIR model DFE](local-stability-of-the-viral-load-sir-model-dfe.md)

## Sources

- R. Della Marca, N. Loy, A. Tosin, "An SIR-like kinetic model tracking individuals' viral load", arXiv:2106.14480 (2021). <https://doi.org/10.48550/arXiv.2106.14480> — Section 6 (Discussion and conclusion).
