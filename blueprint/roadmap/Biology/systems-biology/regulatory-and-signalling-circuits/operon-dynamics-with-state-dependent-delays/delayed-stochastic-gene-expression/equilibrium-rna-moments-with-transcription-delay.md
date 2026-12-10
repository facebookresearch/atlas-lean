# Equilibrium RNA moments with transcription delay

This page concerns the number of available RNA transcripts of a gene that switches on and off, when each transcript becomes available only after a random transcription delay. It asks for the mean and the variance of this number in equilibrium.

**Model.** A gene switches between inactive and active states at rates $\lambda_1^+$ (on) and $\lambda_1^-$ (off); set $\tau_1=1/(\lambda_1^++\lambda_1^-)$. An active gene produces RNA at rate $\lambda_2$. Each transcript becomes available only after an independent random delay $G_2\sim\mu$. Available transcripts degrade at rate $1/\tau_2$; there is no degradation during the delay:

$$\text{inactive}\ \underset{\lambda_1^-}{\overset{\lambda_1^+}{\rightleftharpoons}}\ \text{active},\qquad \text{active}(t)\xrightarrow{\lambda_2}\text{active}(t)+\text{RNA}(t+G_2).$$

Let $\mathcal N_2$ be the number of available RNA (per gene copy). Let $G_2,G_2'\sim\mu$ be independent.

**Theorem.** In equilibrium, $\mathbf E[\mathcal N_2]=\lambda_1^+\lambda_2\tau_1\tau_2$ and

$$\mathbf{Var}[\mathcal N_2]=\lambda_1^+\lambda_2\tau_1\tau_2+\lambda_1^+\lambda_1^-\lambda_2^2\tau_1^2\tau_2^2\,\frac{\tau_1}{\tau_1+\tau_2}\,\frac{\tau_1\mathbf E\big[e^{-|G_2-G_2'|/\tau_1}\big]-\tau_2\mathbf E\big[e^{-|G_2-G_2'|/\tau_2}\big]}{\tau_1-\tau_2}$$

(for $\tau_1=\tau_2$, the continuous extension).

The mean does not depend on the delay. The delay enters the variance only through the Laplace-type quantities $\mathbf E[e^{-|G_2-G_2'|/\tau}]$ of the difference of two independent delays.

## Proof sketch

The RNA count is a linear birth–death process driven by the Markov telegraph signal of the gene, so equilibrium moments follow from Campbell-type formulas for marked Poisson processes. A transcript created at time $s$ is present at $t$ iff $s+G_2\le t$ and it survives an $\mathrm{Exp}(1/\tau_2)$ lifetime started when it becomes available, at time $s+G_2$. Covariances between two transcripts created at different times therefore involve $|G_2-G_2'|$ smoothed against the exponential kernels of the gene switch and of RNA decay. The key identity, for $T,T'$ i.i.d. exponential with mean $\sigma$, independent delays $G,G'$ with a common distribution and independent of $T,T'$, a real number $t$ and $\tau>0$,

$$\mathbf E\big[e^{-|t+T+G-T'-G'|/\tau}\big]=\frac{\tau}{\tau+\sigma}\cdot\frac{\tau\mathbf E[e^{-|G'-G-t|/\tau}]-\sigma\mathbf E[e^{-|G'-G-t|/\sigma}]}{\tau-\sigma},$$

reduces these terms to the stated form. With the delay set to zero the formula reduces to the classical delay-free noise decomposition.

## Sources

- Martin Jansen and Peter Pfaffelhuber, "Stochastic gene expression with delay", *Journal of Theoretical Biology* 364 (2015), 355–363, <https://doi.org/10.1016/j.jtbi.2014.09.031>. Preprint version: arXiv:1305.6635v2 (2014), Theorem 3.2, <https://doi.org/10.48550/arXiv.1305.6635>.
