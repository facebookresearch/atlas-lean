# Equilibrium moments of the on/off gene state

This page concerns one copy of a gene that switches at random between an inactive and an active state. It asks for the mean, the variance and the autocovariance in equilibrium of the number of active genes.

**Model.** A gene switches between inactive and active states at rates $\lambda_1^+$ (on) and $\lambda_1^-$ (off); set $\tau_1=1/(\lambda_1^++\lambda_1^-)$:

$$\text{inactive}\ \underset{\lambda_1^-}{\overset{\lambda_1^+}{\rightleftharpoons}}\ \text{active}.$$

Let $\mathcal N_1(t)$ be the number of active genes (per gene copy, so $0$ or $1$) at time $t\in\mathbb R$, and write $\mathcal N_1$ for $\mathcal N_1(t)$ at any fixed time.

**Proposition.** In equilibrium, $\mathbf E[\mathcal N_1]=\lambda_1^+\tau_1$, $\mathbf{Var}[\mathcal N_1]=\lambda_1^+\lambda_1^-\tau_1^2$, and $\mathbf{Cov}[\mathcal N_1(0),\mathcal N_1(t)]=\lambda_1^+\lambda_1^-\tau_1^2e^{-|t|/\tau_1}$.

## Sources

- Martin Jansen and Peter Pfaffelhuber, "Stochastic gene expression with delay", *Journal of Theoretical Biology* 364 (2015), 355–363, <https://doi.org/10.1016/j.jtbi.2014.09.031>. Preprint version: arXiv:1305.6635v2 (2014), Section 2 (model), Proposition 3.1, <https://doi.org/10.48550/arXiv.1305.6635>.
