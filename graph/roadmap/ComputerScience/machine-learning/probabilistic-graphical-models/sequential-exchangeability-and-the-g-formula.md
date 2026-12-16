# Sequential exchangeability and the g-formula

Fix $K \ge 1$ time points, finite-valued covariates $L_0, \dots, L_{K-1}$, treatments
$A_0, \dots, A_{K-1}$ and an outcome $Y$, observed in the order $L_0, A_0, L_1, A_1, \dots, Y$, and a static
treatment regime $\bar a = (a_0, \dots, a_{K-1})$ with counterfactual outcome $Y^{\bar a}$ and
counterfactual covariates $L_t^{\bar a}$. Write $\bar l_t = (l_0, \dots, l_t)$ and
$\bar a_t = (a_0, \dots, a_t)$. Assume consistency (if $\bar A = \bar a$ then $Y = Y^{\bar a}$, and
likewise for covariates), sequential exchangeability ($Y^{\bar a}$ is independent of $A_t$ given
$\bar L_t = \bar l_t$ and $\bar A_{t-1} = \bar a_{t-1}$, for every $t$) and positivity
($P(A_t = a_t \mid \bar L_t = \bar l_t, \bar A_{t-1} = \bar a_{t-1}) > 0$ whenever the conditioning event has
positive probability). Then

$$\mathbb{E}[Y^{\bar a}] = \sum_{\bar l} \mathbb{E}[Y \mid \bar L = \bar l, \bar A = \bar a] \prod_{t=0}^{K-1} P(L_t = l_t \mid \bar L_{t-1} = \bar l_{t-1}, \bar A_{t-1} = \bar a_{t-1}),$$

the sum ranging over covariate histories whose conditioning events have positive probability.

## Expansion

- Define a static treatment strategy $\bar a=(a_0,\dots,a_{K-1})$ and the counterfactual outcome $Y^{\bar a}$ under it (Hernán and Robins, 2025, Section 19.2, p. 250).
- Define sequential consistency: $Y^{\bar a}=Y$ if $\bar A=\bar a$, and $\bar L_t^{\bar a}=\bar L_t$ if $\bar A_{t-1}=\bar a_{t-1}$ (Hernán and Robins, 2025, Technical Point 19.2, p. 255).
- Define sequential positivity: $P(A_t=a_t\mid\bar L_t=\bar l_t,\bar A_{t-1}=\bar a_{t-1})>0$ whenever $P(\bar L_t=\bar l_t,\bar A_{t-1}=\bar a_{t-1})>0$ (Hernán and Robins, 2025, Technical Point 19.2, p. 255).
- Define static sequential exchangeability: $Y^{\bar a}$ is independent of $A_t$ given $\bar A_{t-1}=\bar a_{t-1}$ and $\bar L_t$, for every $t$ (Hernán and Robins, 2025, Section 19.5, p. 257).

## Related topics

- [The intervention $\mathrm{do}(X_k = a)$](causal-bayesian-networks/intervene.md)

## Sources

- M. A. Hernán and J. M. Robins, *Causal Inference: What If*, Chapman & Hall/CRC (author copy, January 2025 revision): sequential exchangeability (Section 19.4) and the g-formula for time-varying treatments (Section 21.1). <https://static1.squarespace.com/static/675db8b0dd37046447128f5f/t/677676888e31cc50c2c33877/1735816881944/hernanrobins_WhatIf_2jan25.pdf>
