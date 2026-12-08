# Law of large numbers for autoregulated protein

This page concerns the deterministic limit of the protein density in the standard on/off gene model with transcription, translation, decay and autoregulation by the protein, when gene and mRNA dynamics are fast compared with protein dynamics. It asks which ordinary differential equation the rescaled protein amount follows for large system size.

**Model.** A gene switches between an off and an on state, transcribes mRNA when on, mRNA is translated into protein, and mRNA and protein decay. Under negative (positive) autoregulation the switching-off (switching-on) rate is proportional to the current amount of protein. In the source's scaled parameters, $M$ is the total number of genes, $\kappa_1^+$ and $\kappa_1^-$ are the rates of switching genes on and off, $\kappa_2$ and $\nu_2$ those of mRNA production and degradation, and $\kappa_3$ and $\nu_3$ those of protein production and degradation. Under negative (positive) feedback the switching-off (switching-on) rate is $\kappa_1^\ominus$ ($\kappa_1^\oplus$) per unit of protein density. The system size is $N$, $X_P$ is the number of proteins, and $V^N_P = X_P/N$ is the protein density. Gene and mRNA dynamics are fast compared with protein dynamics, so stochastic averaging over the fast variables applies.

$V_R$ is the scaled number of mRNA molecules. $\pi_v$ is the quasi-stationary distribution of the fast gene and mRNA subsystem when the protein density is held fixed at $v$, and $\mathbb E_{\pi_v}$ is expectation under $\pi_v$. $\dot v_P$ is the time derivative of $v_P$. $\Rightarrow$ denotes weak convergence (convergence in distribution) of random variables and of stochastic processes. The result covers the models without feedback, with negative feedback and with positive feedback.

**Theorem.** If the initial densities converge, $V^N_P \Rightarrow v_P$, the solution of $\dot v_P = F(v_P)$, where $F(v) = \kappa_3\, \mathbb E_{\pi_v}[V_R] - \nu_3 v$ is translation (at rate $\kappa_3$ times the mRNA level averaged over the quasi-stationary distribution $\pi_v$ of the fast subsystem, which depends on $v$ through feedback) minus protein decay at rate $\nu_3$; the equilibrium $v_P^*$ solves $F(v_P^*) = 0$.

## Sources

- P. Czuppon, P. Pfaffelhuber, "Limits of noise for autoregulated gene expression", Journal of Mathematical Biology 77 (2018) 1153–1191, Section 3.1, Theorem 1 (Eqs. 4–5), <https://doi.org/10.1007/s00285-018-1248-4> (PMC6153675).
