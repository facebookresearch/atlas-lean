# Equilibrium protein moments with delays

This page concerns the number of available proteins of a gene that switches on and off, when both RNA transcripts and proteins become available only after random transcription and translation delays. It asks for the mean and the variance of this number in equilibrium.

**Model.** A gene switches between inactive and active states at rates $\lambda_1^+$ (on) and $\lambda_1^-$ (off); set $\tau_1=1/(\lambda_1^++\lambda_1^-)$. An active gene produces RNA at rate $\lambda_2$. Each transcript becomes available only after an independent random delay $G_2\sim\mu$. Each available transcript initiates translation at rate $\lambda_3$. Each protein becomes available after an independent delay $G_3\sim\nu$. Available transcripts (resp. proteins) degrade at rate $1/\tau_2$ ($1/\tau_3$); there is no degradation during the delay:

$$\text{inactive}\ \underset{\lambda_1^-}{\overset{\lambda_1^+}{\rightleftharpoons}}\ \text{active},\qquad \text{active}(t)\xrightarrow{\lambda_2}\text{active}(t)+\text{RNA}(t+G_2),\qquad \text{RNA}(t)\xrightarrow{\lambda_3}\text{RNA}(t)+\text{protein}(t+G_3).$$

Let $\mathcal N_3$ be the number of available protein (per gene copy). Let $G_2,G_2'\sim\mu$ and $G_3,G_3'\sim\nu$ be independent.

**Theorem.** In equilibrium, $\mathbf E[\mathcal N_3]=\lambda_1^+\lambda_2\lambda_3\tau_1\tau_2\tau_3$ and

$$\mathbf{Var}[\mathcal N_3]=\lambda_1^+\lambda_2\lambda_3\tau_1\tau_2\tau_3+\lambda_1^+\lambda_2\lambda_3^2\tau_1\tau_2\tau_3^2\,A+\lambda_1^+\lambda_1^-\lambda_2^2\lambda_3^2\tau_1^2\tau_2^2\tau_3^2\,B,$$

with

$$A=\frac{\tau_2}{\tau_2+\tau_3}\,\frac{\tau_2\mathbf E\big[e^{-|G_3-G_3'|/\tau_2}\big]-\tau_3\mathbf E\big[e^{-|G_3-G_3'|/\tau_3}\big]}{\tau_2-\tau_3}$$

and, writing $e_j=\mathbf E\big[e^{-|G_3-G_3'+G_2-G_2'|/\tau_j}\big]$ for $j=1,2,3$,

$$B=\frac{\tau_1}{\tau_1+\tau_3}\Big(\frac{\tau_1^2}{\tau_1+\tau_2}\,\frac{\tau_1e_1-\tau_2e_2}{(\tau_1-\tau_3)(\tau_1-\tau_2)}-\frac{\tau_3^2}{\tau_2+\tau_3}\,\frac{\tau_2e_2-\tau_3e_3}{(\tau_1-\tau_3)(\tau_2-\tau_3)}\Big)$$

(for coinciding $\tau_j$, the continuous extension).

## Remarks

The source's claims beyond the statement above. Theorem 3.4 and Remark 3.5 (Convexity and deterministic delay): the mean does not depend on the delays, which enter the variance only through the Laplace-type quantities $\mathbf E[e^{-|D-D'|/\tau}]$ of the difference of two independent delays; when both delays are deterministic, the protein noise $\mathbf{Var}[\mathcal N_3]/\mathbf E[\mathcal N_3]^2$ equals the known value without delay, equation (4) of Paulsson (2005).

## Sources

- Martin Jansen and Peter Pfaffelhuber, "Stochastic gene expression with delay", *Journal of Theoretical Biology* 364 (2015), 355–363, <https://doi.org/10.1016/j.jtbi.2014.09.031>. Preprint version: arXiv:1305.6635v2 (2014), Section 2 (model), Theorem 3.4 and Remark 3.5, <https://doi.org/10.48550/arXiv.1305.6635>.
