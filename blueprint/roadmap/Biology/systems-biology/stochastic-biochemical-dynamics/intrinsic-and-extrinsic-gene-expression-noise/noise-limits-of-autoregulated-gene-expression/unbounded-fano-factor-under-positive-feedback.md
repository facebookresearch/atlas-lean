# Unbounded Fano factor under positive feedback

This page compares the protein noise of a gene that enhances its own transcription with that of an unregulated gene with the same mean protein level. The setting is the standard on/off gene model with abundant protein and fast gene and mRNA dynamics. It asks whether positive feedback puts a limit on the protein Fano factor.

**Model.** A gene switches between an off and an on state, transcribes mRNA when on, mRNA is translated into protein, and mRNA and protein decay. Under positive autoregulation the switching-on rate is proportional to the current amount of protein. In the source's scaled parameters, $M$ is the total number of genes, $\kappa_1^+$ and $\kappa_1^-$ are the rates of switching genes on and off, $\kappa_2$ and $\nu_2$ those of mRNA production and degradation, and $\kappa_3$ and $\nu_3$ those of protein production and degradation. Under positive feedback the switching-on rate is $\kappa_1^\oplus$ per unit of protein density. The system size is $N$, $X_P$ is the number of proteins, and $V^N_P = X_P/N$ is the protein density. Gene and mRNA dynamics are fast compared with protein dynamics.

The deterministic limit $v_P$ of $V^N_P$ solves $\dot v_P = F(v_P)$ with $F(v) = \kappa_3\, \mathbb E_{\pi_v}[V_R] - \nu_3 v$. Here $V_R$ is the scaled number of mRNA molecules, and $\mathbb E_{\pi_v}$ is expectation under the quasi-stationary distribution $\pi_v$ of the fast gene and mRNA subsystem at fixed protein density $v$. The equilibrium $v_P^*$ solves $F(v_P^*) = 0$, and $F'$ is the derivative of $F$. $F'(v_P^*) \to 0^-$ means that this derivative approaches $0$ through negative values. The protein Fano factor is
$$\frac{\mathbb V[X_P]}{\mathbb E[X_P]} \approx -\frac{c(v_P^*)}{2\,F'(v_P^*)\, v_P^*}.$$
In this formula, $\mathbb V[X_P]$ and $\mathbb E[X_P]$ are the variance and the mean of the number of proteins in equilibrium. The effective diffusion coefficient $c$ is
$$c(v_P) = \begin{cases} \dfrac{M\kappa_1^+\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^+)}\Big(\dfrac{2\kappa_1^-\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^+)^2} + \dfrac{2\kappa_3}{\nu_2} + 1\Big) + \nu_3 v_P & \text{no feedback},\\ \dfrac{M\kappa_1^\oplus\kappa_2\kappa_3 v_P}{\nu_2(\kappa_1^- + \kappa_1^\oplus v_P)}\Big(\dfrac{2\kappa_1^-\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^\oplus v_P)^2} + \dfrac{2\kappa_3}{\nu_2} + 1\Big) + \nu_3 v_P & \text{positive feedback}. \end{cases}$$

**Proposition.** Positive feedback flattens $F$ at the equilibrium ($F'(v_P^*) \to 0^-$), so the Fano factor is potentially unbounded.

## Expansion

Feedback enters through $F'$: positive feedback subtracts a restoring term from the protein decay. It also changes $c$ through the gene-switching noise.

## Sources

- P. Czuppon, P. Pfaffelhuber, "Limits of noise for autoregulated gene expression", Journal of Mathematical Biology 77 (2018) 1153–1191, Section 3.4 (Eq. 16), <https://doi.org/10.1007/s00285-018-1248-4> (PMC6153675).
