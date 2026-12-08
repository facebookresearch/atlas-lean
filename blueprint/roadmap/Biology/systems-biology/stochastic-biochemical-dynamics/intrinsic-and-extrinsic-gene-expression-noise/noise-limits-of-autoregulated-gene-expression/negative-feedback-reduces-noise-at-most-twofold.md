# Negative feedback reduces noise at most twofold

This page compares the protein noise of a gene that represses its own transcription with that of an unregulated gene with the same mean protein level. The setting is the standard on/off gene model with abundant protein and fast gene and mRNA dynamics. It asks how far negative feedback can lower the protein Fano factor.

**Model.** A gene switches between an off and an on state, transcribes mRNA when on, mRNA is translated into protein, and mRNA and protein decay. Under negative autoregulation the switching-off rate is proportional to the current amount of protein. In the source's scaled parameters, $M$ is the total number of genes, $\kappa_1^+$ and $\kappa_1^-$ are the rates of switching genes on and off, $\kappa_2$ and $\nu_2$ those of mRNA production and degradation, and $\kappa_3$ and $\nu_3$ those of protein production and degradation. Under negative feedback the switching-off rate is $\kappa_1^\ominus$ per unit of protein density. The system size is $N$, $X_P$ is the number of proteins, and $V^N_P = X_P/N$ is the protein density. Gene and mRNA dynamics are fast compared with protein dynamics. Under the abundant-protein scaling, $X_P = O(N)$, which means that the number of proteins is of order $N$.

The deterministic limit $v_P$ of $V^N_P$ solves $\dot v_P = F(v_P)$ with $F(v) = \kappa_3\, \mathbb E_{\pi_v}[V_R] - \nu_3 v$. Here $V_R$ is the scaled number of mRNA molecules, and $\mathbb E_{\pi_v}$ is expectation under the quasi-stationary distribution $\pi_v$ of the fast gene and mRNA subsystem at fixed protein density $v$. The equilibrium $v_P^*$ solves $F(v_P^*) = 0$, and $F'$ is the derivative of $F$. The protein Fano factor is
$$\frac{\mathbb V[X_P]}{\mathbb E[X_P]} \approx -\frac{c(v_P^*)}{2\,F'(v_P^*)\, v_P^*}.$$
In this formula, $\mathbb V[X_P]$ and $\mathbb E[X_P]$ are the variance and the mean of the number of proteins in equilibrium. The effective diffusion coefficient $c$ is
$$c(v_P) = \begin{cases} \dfrac{M\kappa_1^+\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^+)}\Big(\dfrac{2\kappa_1^-\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^+)^2} + \dfrac{2\kappa_3}{\nu_2} + 1\Big) + \nu_3 v_P & \text{no feedback},\\ \dfrac{M\kappa_1^+\kappa_2\kappa_3}{\nu_2(\kappa_1^\ominus v_P + \kappa_1^+)}\Big(\dfrac{2\kappa_1^\ominus v_P\kappa_2\kappa_3}{\nu_2(\kappa_1^\ominus v_P + \kappa_1^+)^2} + \dfrac{2\kappa_3}{\nu_2} + 1\Big) + \nu_3 v_P & \text{negative feedback}. \end{cases}$$
The unregulated gene with the same mean protein level has the same parameters, except that its switching-off rate is $\kappa_1^- = \kappa_1^\ominus v_P^*$. So both models have the same equilibrium $v_P^*$. Under strong repression, the gene is off most of the time.

**Proposition.** Compared with the unregulated gene with the same mean protein level, negative feedback makes $F'(v_P^*)$ more negative and reduces the Fano factor, but under the abundant-protein scaling ($X_P = O(N)$) by at most a factor of $2$: the Fano factor is at least $1/2$, approached under strong repression when mRNA noise is negligible.

These results assume abundant protein; for small amounts of protein under strong repression the source shows that the Fano factor can become arbitrarily small.

## Expansion

Feedback enters through $F'$: negative feedback adds a restoring term to the protein decay. It also changes $c$ through the gene-switching noise, and balancing the two effects yields the factor-two bound for repression.

## Sources

- P. Czuppon, P. Pfaffelhuber, "Limits of noise for autoregulated gene expression", Journal of Mathematical Biology 77 (2018) 1153–1191, Section 3.4 (Eq. 16) and Section 4.6, <https://doi.org/10.1007/s00285-018-1248-4> (PMC6153675).
