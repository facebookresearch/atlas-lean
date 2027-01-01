# Equilibrium RNA moments with transcription delay

This page concerns the number of available RNA transcripts of a gene that switches on and off, when each transcript becomes available only after a random transcription delay. It asks for the mean and the variance of this number in equilibrium.

**Model.** A gene switches between inactive and active states at rates $\lambda_1^+$ (on) and $\lambda_1^-$ (off); set $\tau_1=1/(\lambda_1^++\lambda_1^-)$. An active gene produces RNA at rate $\lambda_2$. Each transcript becomes available only after an independent random delay $G_2\sim\mu$. Available transcripts degrade at rate $1/\tau_2$; there is no degradation during the delay:

$$\text{inactive}\ \underset{\lambda_1^-}{\overset{\lambda_1^+}{\rightleftharpoons}}\ \text{active},\qquad \text{active}(t)\xrightarrow{\lambda_2}\text{active}(t)+\text{RNA}(t+G_2).$$

Let $\mathcal N_2$ be the number of available RNA (per gene copy). Let $G_2,G_2'\sim\mu$ be independent.

**Theorem.** In equilibrium, $\mathbf E[\mathcal N_2]=\lambda_1^+\lambda_2\tau_1\tau_2$ and

$$\mathbf{Var}[\mathcal N_2]=\lambda_1^+\lambda_2\tau_1\tau_2+\lambda_1^+\lambda_1^-\lambda_2^2\tau_1^2\tau_2^2\,\frac{\tau_1}{\tau_1+\tau_2}\,\frac{\tau_1\mathbf E\big[e^{-|G_2-G_2'|/\tau_1}\big]-\tau_2\mathbf E\big[e^{-|G_2-G_2'|/\tau_2}\big]}{\tau_1-\tau_2}$$

(for $\tau_1=\tau_2$, the continuous extension).

## Remarks

The source's claims beyond the statement above. Theorems 3.2 and 3.4 and Remarks 3.3 and 3.5 (Convexity and deterministic delay): the means do not depend on the delays, which enter the variances only through quantities $\mathbf E[e^{-|D-D'|/\tau}]$ for two independent delays $D, D'$; these equal $1$ for deterministic delays and are smaller otherwise. For a deterministic delay the RNA noise $\mathbf{Var}[\mathcal N_2]/\mathbf E[\mathcal N_2]^2$ equals its value without delay, equation (5) of Paulsson (2005).

## Sources

- Martin Jansen and Peter Pfaffelhuber, "Stochastic gene expression with delay", *Journal of Theoretical Biology* 364 (2015), 355–363, <https://doi.org/10.1016/j.jtbi.2014.09.031>. Preprint version: arXiv:1305.6635v2 (2014), Section 2 (model), Theorem 3.2, Remark 3.3, Theorem 3.4 and Remark 3.5, <https://doi.org/10.48550/arXiv.1305.6635>.
