# Random transcription delays reduce RNA variance

This page compares the equilibrium variance of the number of available RNA, in a gene expression model with a random transcription delay, with its value without delay. It asks how the randomness of the delay affects RNA noise.

**Model.** A gene switches between inactive and active states at rates $\lambda_1^+$ (on) and $\lambda_1^-$ (off); set $\tau_1=1/(\lambda_1^++\lambda_1^-)$. An active gene produces RNA at rate $\lambda_2$. Each transcript becomes available only after an independent random delay $G_2\sim\mu$. Available transcripts degrade at rate $1/\tau_2$; there is no degradation during the delay. Let $\mathcal N_2$ be the number of available RNA (per gene copy), and let $\mathbf{Var}[\mathcal N_2]$ be its variance in equilibrium. The delay-free value is the value of this variance when every delay is zero. The distribution $\mu$ is a point mass when it puts all its mass on one value, that is, when the delay is deterministic.

**Proposition.** In equilibrium, $\mathbf{Var}[\mathcal N_2]\le\lambda_1^+\lambda_2\tau_1\tau_2+\lambda_1^+\lambda_1^-\lambda_2^2\tau_1^2\tau_2^2\frac{\tau_1}{\tau_1+\tau_2}$, the delay-free value, with equality iff $\mu$ is a point mass: random transcription delays strictly reduce equilibrium RNA noise.

## Proof sketch

Let $G_2,G_2'\sim\mu$ be independent. By [Equilibrium RNA moments with transcription delay](equilibrium-rna-moments-with-transcription-delay.md), the delay enters $\mathbf{Var}[\mathcal N_2]$ only through the factor $\mathbf E[\phi(S)]$ that multiplies $\lambda_1^+\lambda_1^-\lambda_2^2\tau_1^2\tau_2^2\frac{\tau_1}{\tau_1+\tau_2}$, where $S=|G_2-G_2'|$ and $\phi(s)=\frac{\tau_1e^{-s/\tau_1}-\tau_2e^{-s/\tau_2}}{\tau_1-\tau_2}$ for $s\ge0$ (for $\tau_1=\tau_2$, its continuous extension). Then $\phi(0)=1$ and $\phi'(s)=\frac{e^{-s/\tau_2}-e^{-s/\tau_1}}{\tau_1-\tau_2}<0$ for $s>0$, so $\mathbf E[\phi(S)]\le1$, with equality iff $S=0$ almost surely, that is, iff $\mu$ is a point mass.

## Sources

- Martin Jansen and Peter Pfaffelhuber, "Stochastic gene expression with delay", *Journal of Theoretical Biology* 364 (2015), 355–363, <https://doi.org/10.1016/j.jtbi.2014.09.031>. Preprint version: arXiv:1305.6635v2 (2014), Remark after Theorem 3.2 (Convexity and deterministic delay), <https://doi.org/10.48550/arXiv.1305.6635>.
