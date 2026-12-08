# Equilibrium Fano factor of autoregulated protein

This page concerns the noise in the number of proteins in equilibrium for the standard on/off gene model with autoregulation and fast gene and mRNA dynamics. It asks how the protein Fano factor, the variance divided by the mean, follows from the diffusion limit of the protein fluctuations.

**Model.** A gene switches between an off and an on state, transcribes mRNA when on, mRNA is translated into protein, and mRNA and protein decay. Under negative (positive) autoregulation the switching-off (switching-on) rate is proportional to the current amount of protein. In the source's scaled parameters, $M$ is the total number of genes, $\kappa_1^+$ and $\kappa_1^-$ are the rates of switching genes on and off, $\kappa_2$ and $\nu_2$ those of mRNA production and degradation, and $\kappa_3$ and $\nu_3$ those of protein production and degradation. Under negative (positive) feedback the switching-off (switching-on) rate is $\kappa_1^\ominus$ ($\kappa_1^\oplus$) per unit of protein density. The system size is $N$, $X_P$ is the number of proteins, and $V^N_P = X_P/N$ is the protein density. Gene and mRNA dynamics are fast compared with protein dynamics.

By the law of large numbers and the central limit theorem for this model, $V^N_P$ converges in distribution to $v_P$, the solution of $\dot v_P = F(v_P)$. Here $F(v) = \kappa_3\, \mathbb E_{\pi_v}[V_R] - \nu_3 v$, where $V_R$ is the scaled number of mRNA molecules and $\mathbb E_{\pi_v}$ is expectation under the quasi-stationary distribution $\pi_v$ of the fast gene and mRNA subsystem at fixed protein density $v$. Also $\sqrt N\,(V^N_P - v_P)$ converges in distribution to $U$, which solves $dU = F'(v_P)\,U\,dt + \sqrt{c(v_P)}\,dW$. Here $F'$ is the derivative of $F$, $W$ is a standard Brownian motion, and $c$ is the effective diffusion coefficient
$$c(v_P) = \begin{cases} \dfrac{M\kappa_1^+\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^+)}\Big(\dfrac{2\kappa_1^-\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^+)^2} + \dfrac{2\kappa_3}{\nu_2} + 1\Big) + \nu_3 v_P & \text{no feedback},\\ \dfrac{M\kappa_1^+\kappa_2\kappa_3}{\nu_2(\kappa_1^\ominus v_P + \kappa_1^+)}\Big(\dfrac{2\kappa_1^\ominus v_P\kappa_2\kappa_3}{\nu_2(\kappa_1^\ominus v_P + \kappa_1^+)^2} + \dfrac{2\kappa_3}{\nu_2} + 1\Big) + \nu_3 v_P & \text{negative feedback},\\ \dfrac{M\kappa_1^\oplus\kappa_2\kappa_3 v_P}{\nu_2(\kappa_1^- + \kappa_1^\oplus v_P)}\Big(\dfrac{2\kappa_1^-\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^\oplus v_P)^2} + \dfrac{2\kappa_3}{\nu_2} + 1\Big) + \nu_3 v_P & \text{positive feedback}. \end{cases}$$
The equilibrium $v_P^*$ solves $F(v_P^*) = 0$, with $F'(v_P^*) < 0$. $\mathbb V[X_P]$ and $\mathbb E[X_P]$ are the variance and the mean of the number of proteins in equilibrium, and their ratio is the protein Fano factor. $\mathbb V[U]$ is the stationary variance of $U$.

**Proposition.** In equilibrium $U$ is an Ornstein–Uhlenbeck process with variance $c(v_P^*) / \big(-2F'(v_P^*)\big)$, so the protein Fano factor is
$$\frac{\mathbb V[X_P]}{\mathbb E[X_P]} \approx \frac{\mathbb V[U]}{v_P^*} = -\frac{c(v_P^*)}{2\,F'(v_P^*)\, v_P^*},$$
independent of $N$.

## Expansion

For the linear SDE $dU = F'(v^*)U\,dt + \sqrt{c(v^*)}\,dW$ with $F'(v^*) < 0$, Itô's formula for $U^2$ gives $\frac{d}{dt}\mathbb E[U^2] = 2F'(v^*)\mathbb E[U^2] + c(v^*)$, whose fixed point is the stationary variance above. Multiplying by $N$ converts the density variance to molecule numbers and $N v^*_P$ is the mean, which produces the dimensionless ratio. The formula exchanges the limits $t \to \infty$ and $N \to \infty$; stochastic simulations agree closely and improve on earlier linear-noise approximations.

## Sources

- P. Czuppon, P. Pfaffelhuber, "Limits of noise for autoregulated gene expression", Journal of Mathematical Biology 77 (2018) 1153–1191, Section 3.2, Remark 1 (Eqs. 10–14), <https://doi.org/10.1007/s00285-018-1248-4> (PMC6153675).
