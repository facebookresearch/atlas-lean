# Random transcription delays reduce RNA variance

This page compares the equilibrium variance of the number of available RNA, in a gene expression model with a random transcription delay, with its value without delay. It asks how the randomness of the delay affects RNA noise.

**Model.** A gene switches between inactive and active states at rates $\lambda_1^+$ (on) and $\lambda_1^-$ (off); set $\tau_1=1/(\lambda_1^++\lambda_1^-)$. An active gene produces RNA at rate $\lambda_2$. Each transcript becomes available only after an independent random delay $G_2\sim\mu$. Available transcripts degrade at rate $1/\tau_2$; there is no degradation during the delay. Let $\mathcal N_2$ be the number of available RNA (per gene copy), and let $\mathbf{Var}[\mathcal N_2]$ be its variance in equilibrium. The delay-free value is the value of this variance when every delay is zero. The distribution $\mu$ is a point mass when it puts all its mass on one value, that is, when the delay is deterministic.

**Proposition.** In equilibrium, $\mathbf{Var}[\mathcal N_2]\le\lambda_1^+\lambda_2\tau_1\tau_2+\lambda_1^+\lambda_1^-\lambda_2^2\tau_1^2\tau_2^2\frac{\tau_1}{\tau_1+\tau_2}$, the delay-free value, with equality iff $\mu$ is a point mass: random transcription delays strictly reduce equilibrium RNA noise.

## Sources

- Martin Jansen and Peter Pfaffelhuber, "Stochastic gene expression with delay", *Journal of Theoretical Biology* 364 (2015), 355–363, <https://doi.org/10.1016/j.jtbi.2014.09.031>. Preprint version: arXiv:1305.6635v2 (2014), Section 2 (model), Remark 3.3 (Convexity and deterministic delay), <https://doi.org/10.48550/arXiv.1305.6635>.
