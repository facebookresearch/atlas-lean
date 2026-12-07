# Double robustness of the Bayesian AIPW estimator

This page concerns the average treatment effect of a binary treatment, with possibly more covariates than observations. The effect is estimated by averaging the doubly robust (AIPW) estimating function over posterior draws of the propensity and outcome models. The question is how fast the posterior of that function concentrates around the true effect.

Observe i.i.d. $D_i = (X_i, T_i, Y_i)$, $i = 1, \dots, n$, from a distribution $P_0$, and write $D = (D_1, \dots, D_n)$. Here $X_i \in \mathbb{R}^p$ ($p$ possibly larger than $n$), $T_i$ is a binary treatment, and the outcome is $Y_i = Y_i(T_i)$ (SUTVA), where $Y(t)$ is the potential outcome under treatment $T = t$. Assume **unconfoundedness** $T \perp Y(t) \mid X$ for $t = 0, 1$ and **positivity** $\delta < P(T = 1 \mid X) < 1 - \delta$ for some $\delta \in (0,1)$. The target is $\Delta^* = E\{Y(1) - Y(0)\}$.

Let $\Psi$ collect the parameters of a propensity model $p_{ti} = P(T_i = t \mid X_i)$ and an outcome model $m_{ti} = E(Y_i \mid T_i = t, X_i)$. The augmented inverse-probability-weighted (doubly robust) estimating function (eq. 1) is

$$\Delta(D, \Psi) = \frac1n\sum_{i=1}^n\Big[\frac{T_iY_i - (T_i - p_{1i})m_{1i}}{p_{1i}} - \frac{(1-T_i)Y_i + (T_i - p_{1i})m_{0i}}{p_{0i}}\Big], \qquad p_{0i} = 1 - p_{1i}.$$

**Estimator (eq. 2).** Given posterior draws $\Psi^{(1)}, \dots, \Psi^{(B)}$ from the posterior $[\Psi \mid D]$,

$$\hat\Delta = E_{\Psi \mid D}[\Delta(D, \Psi)] \approx \frac1B\sum_{b=1}^B \Delta(D, \Psi^{(b)}).$$

**Contraction assumption.** Let $p_t = (p_{t1}, \dots, p_{tn})$ and $m_t = (m_{t1}, \dots, m_{tn})$, and let $p_t^*, m_t^*$ be their true values. Let $\|\cdot\|$ be the Euclidean norm and let $P_n$ be the posterior from a sample of size $n$. The supremum runs over the data distributions $P_0$ considered. There are rates $\epsilon_{nt}, \epsilon_{ny} \to 0$ and constants $M_t, M_y > 0$ with (a) $\sup_{P_0}E_{P_0}P_n(n^{-1/2}\|p_t - p_t^*\| > M_t\epsilon_{nt} \mid D) \to 0$ and (b) $\sup_{P_0}E_{P_0}P_n(n^{-1/2}\|m_t - m_t^*\| > M_y\epsilon_{ny} \mid D) \to 0$, for $t = 0, 1$.

The regularity conditions are the additional assumptions that the source lists in its Supporting Information A. In the statement, $M > 0$ is a constant, and $\eta_n \to 0$ is the contraction rate of the one of (a), (b) that holds.

**Theorem.** Under positivity, unconfoundedness, SUTVA, regularity conditions, and both (a) and (b), $\sup_{P_0}E_{P_0}P_n\big(|\Delta(D,\Psi) - \Delta^*| > M\epsilon_n \mid D\big) \to 0$, with $\epsilon_n = \max(n^{-1/2}, \epsilon_{nt}\epsilon_{ny})$ (eq. 5). If only one of (a), (b) holds, with rate $\eta_n$, then (eq. 5) holds with $\epsilon_n = \max(n^{-1/2}, \eta_n)$. Hence the posterior mean $\hat\Delta$ is consistent if either nuisance model is right.

## Expansion

The error of $\Delta(D,\Psi)$ splits into a centred empirical average (order $n^{-1/2}$) plus a bias term that is a product of propensity and outcome-model errors. This gives the $\epsilon_{nt}\epsilon_{ny}$ rate and the double robustness. The source uses spike-and-slab priors on Gaussian-process or spline basis expansions for the two models in high dimensions.

## Sources

- J. Antonelli, G. Papadogeorgou and F. Dominici, *Causal inference in high dimensions: a marriage between Bayesian modeling and good frequentist properties*, Biometrics 78 (2022), 100-114. <https://doi.org/10.1111/biom.13417> (PMCID: PMC8209114), Section 3.3, Theorem 1.
