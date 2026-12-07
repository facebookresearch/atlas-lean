# Variance estimator consistency for Bayesian AIPW

This page concerns uncertainty quantification for the posterior-averaged doubly robust (AIPW) estimator of an average treatment effect. The variance estimator adds a naive bootstrap variance and a posterior-variance correction. The question is when this estimator recovers the true sampling variance of the point estimator.

The setting is that of [Double robustness of the Bayesian AIPW estimator](double-robustness-of-the-bayesian-aipw-estimator.md). Observe i.i.d. $D_i = (X_i, T_i, Y_i)$, $i = 1, \dots, n$, from a distribution $P_0$, and write $D = (D_1, \dots, D_n)$. Here $X_i \in \mathbb{R}^p$ ($p$ possibly larger than $n$), $T_i$ is a binary treatment, and the outcome is $Y_i = Y_i(T_i)$ (SUTVA), where $Y(t)$ is the potential outcome under treatment $T = t$. Assume **unconfoundedness** $T \perp Y(t) \mid X$ for $t = 0, 1$ and **positivity** $\delta < P(T = 1 \mid X) < 1 - \delta$ for some $\delta \in (0,1)$.

Let $\Psi$ collect the parameters of a propensity model $p_{ti} = P(T_i = t \mid X_i)$ and an outcome model $m_{ti} = E(Y_i \mid T_i = t, X_i)$. The augmented inverse-probability-weighted (doubly robust) estimating function (eq. 1) is

$$\Delta(D, \Psi) = \frac1n\sum_{i=1}^n\Big[\frac{T_iY_i - (T_i - p_{1i})m_{1i}}{p_{1i}} - \frac{(1-T_i)Y_i + (T_i - p_{1i})m_{0i}}{p_{0i}}\Big], \qquad p_{0i} = 1 - p_{1i}.$$

**Estimator (eq. 2).** Given posterior draws $\Psi^{(1)}, \dots, \Psi^{(B)}$ from the posterior $[\Psi \mid D]$,

$$\hat\Delta = E_{\Psi \mid D}[\Delta(D, \Psi)] \approx \frac1B\sum_{b=1}^B \Delta(D, \Psi^{(b)}).$$

**Variance estimator (eq. 4).** With bootstrap resamples $D^{(1)}, \dots, D^{(M)}$ of the data (the posterior is not refit),

$$\hat V = \operatorname{Var}_{D^{(m)}}\big\{E_{\Psi \mid D}[\Delta(D^{(m)}, \Psi)]\big\} + \operatorname{Var}_{\Psi \mid D}[\Delta(D, \Psi)],$$

a naive bootstrap variance plus a posterior-variance correction for nuisance-parameter uncertainty. The true variance of $\hat\Delta$ is its sampling variance over data sets drawn from $P_0$, $V = \operatorname{Var}_D\{E_{\Psi \mid D}[\Delta(D, \Psi)]\}$.

**Contraction assumption.** Let $p_t = (p_{t1}, \dots, p_{tn})$ and $m_t = (m_{t1}, \dots, m_{tn})$, and let $p_t^*, m_t^*$ be their true values. Let $\|\cdot\|$ be the Euclidean norm and let $P_n$ be the posterior from a sample of size $n$. The supremum runs over the data distributions $P_0$ considered. There are rates $\epsilon_{nt}, \epsilon_{ny} \to 0$ and constants $M_t, M_y > 0$ with (a) $\sup_{P_0}E_{P_0}P_n(n^{-1/2}\|p_t - p_t^*\| > M_t\epsilon_{nt} \mid D) \to 0$ and (b) $\sup_{P_0}E_{P_0}P_n(n^{-1/2}\|m_t - m_t^*\| > M_y\epsilon_{ny} \mid D) \to 0$, for $t = 0, 1$. The rate of (a) is $\epsilon_{nt}$ and the rate of (b) is $\epsilon_{ny}$.

The regularity conditions are the additional assumptions that the source lists in its Supporting Information A. The symbol $o_p(n^{-1})$ denotes a quantity that, multiplied by $n$, tends to zero in probability.

**Theorem.** Under positivity, unconfoundedness, SUTVA, the regularity conditions of the double-robustness result and further regularity conditions, if (a) and (b) both hold at rates faster than $n^{-1/4}$, then $\hat V - V = o_p(n^{-1})$, where $V$ is the true variance of $\hat\Delta$.

## Expansion

The correction term in $\hat V$ uses the fact (Freedman, 1999) that the posterior variance of a smooth functional approximates the sampling variance of its posterior mean. This is exactly the parameter uncertainty that resampling with a fixed posterior ignores.

## Sources

- J. Antonelli, G. Papadogeorgou and F. Dominici, *Causal inference in high dimensions: a marriage between Bayesian modeling and good frequentist properties*, Biometrics 78 (2022), 100-114. <https://doi.org/10.1111/biom.13417> (PMCID: PMC8209114), Section 3.3, Theorem 2.
