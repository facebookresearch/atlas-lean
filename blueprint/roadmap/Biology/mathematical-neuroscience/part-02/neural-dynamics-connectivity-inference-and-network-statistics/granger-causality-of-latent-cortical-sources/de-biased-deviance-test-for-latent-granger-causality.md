# De-biased deviance test for latent Granger causality

**Model.** Fix $K \ge 1$ lags, $M$ cortical patches with $r \ge 1$ components each, $N \ge 1$ sensors, a source patch $j$ and a target patch $i \ne j$. For each parameter $\theta$ in an open set $U$, under a probability law $P_\theta$, sensor measurements $y_t \in \mathbb R^N$ and latent source activities $x_t \in \mathbb R^{rM}$ satisfy, almost surely at every integer time $t$, the state-space model

$$y_t = C x_t + n_t,\qquad x_t = \sum_{k=1}^K A_k x_{t-k} + w_t,$$

with a fixed lead-field matrix $C$, where the observation noise $(n_t)$ and the process noise $(w_t)$ are mutually independent sequences of i.i.d. zero-mean Gaussian vectors, $n_t$ with fixed positive definite covariance $R$ and $w_t$ with diagonal covariance $Q$ whose diagonal entries are positive. The parameter $\theta$ consists of the $M_f = K(rM)^2$ VAR coefficients and the diagonal of $Q$. Block 1 of $\theta$ is the $M_d = Kr^2$ cross-coefficients $\theta_{j\mapsto i}$ from patch $j$ to patch $i$; block 0 is the other $M_r = M_f - M_d$ VAR coefficients and the diagonal of $Q$; the reduced model sets $\theta_{j\mapsto i} = 0$. For each $T$ and $\theta \in U$, the law of $y_{1:T}$ under $P_\theta$ has an everywhere positive measurable density $p_T(\cdot;\theta)$ with respect to a fixed measure, and the log-likelihood $\ell_T(\theta) = \log p_T(y_{1:T};\theta)$ is twice continuously differentiable on $U$.

**Statistic.** For a full-model parameter $\hat\theta_f$ and a reduced-model parameter $\hat\theta_r$, with the deviance difference $\mathcal D(j\mapsto i) = 2\big(\ell_T(\hat\theta_f) - \ell_T(\hat\theta_r)\big)$ and the empirical regularization bias $\mathcal B(\theta) = -\dot\ell(\theta)^{\mathsf T}\,\ddot\ell(\theta)^{-1}\,\dot\ell(\theta)$ of a log-likelihood $\ell$ with score $\dot\ell$ and Hessian $\ddot\ell$ (the inverse taken as $0$ when $\ddot\ell(\theta)$ is singular), define the de-biased deviance

$$\mathcal D^{db}(j\mapsto i) = \mathcal D(j\mapsto i) - \mathcal B(\hat\theta_r) + \mathcal B(\hat\theta_f),$$

where $\mathcal B(\hat\theta_f)$ is computed from $\ell_T$ and $\mathcal B(\hat\theta_r)$ from $\ell_T$ restricted to the reduced model, in the block-0 coordinates.

**Theorem.** Let $\theta^* = (\theta_0^*, 0) \in U$ and, for $\delta \in \mathbb R^{M_d}$, let $P^\delta_T = P_{(\theta_0^*,\,\delta/\sqrt T)}$, so that $P^0_T = P_{\theta^*}$. Let $I = LL^{\mathsf T}$ be positive definite with $\frac1T\,\mathbb E_{\theta^*}\big[\dot\ell_T(\theta^*)\,\dot\ell_T(\theta^*)^{\mathsf T}\big] \to I$. Let $\lambda_T \ge 0$, and suppose that for every $\delta$, with $P^\delta_T$-probability tending to one, the fits $\hat\theta_f$ and $\hat\theta_r$ lie in $U$, $\hat\theta_f$ maximizes $\ell_T(\theta) - \lambda_T\,\|A(\theta)\|_1$ over $\theta \in U$, and $\hat\theta_r$ maximizes it over the reduced-model parameters in $U$, where $\|A(\theta)\|_1$ is the sum of the absolute values of all VAR coefficients. Suppose also that for every $\delta$, under $P^\delta_T$: $\ell_T$, its score and its Hessian are jointly measurable in the sample and the parameter, and both fits are measurable; the scaled score $S_T = T^{-1/2}\dot\ell_T(\theta^*)$ converges in distribution to $LZ + I(0,\delta)$ with $Z$ standard normal; $\sqrt T(\hat\theta_f - \theta^*)$ and $\sqrt T(\hat\theta_r - \theta^*)$ are tight; and, for every $c, \varepsilon > 0$, the probability that some $\theta$ with $\|h\| \le c$, where $h = \sqrt T(\theta - \theta^*)$, has $\big|\ell_T(\theta) - \ell_T(\theta^*) - S_T^{\mathsf T}h + \tfrac12 h^{\mathsf T}Ih\big| > \varepsilon$, or $\|T^{-1/2}\dot\ell_T(\theta) - S_T + Ih\| > \varepsilon$, or $\|T^{-1}\ddot\ell_T(\theta) + I\| > \varepsilon$ tends to zero (sup norms). Then, as $T \to \infty$,

$$\mathcal D^{db}(j\mapsto i) \text{ under } P_{\theta^*} \ \xrightarrow{d}\ \chi^2(M_d),\qquad \mathcal D^{db}(j\mapsto i) \text{ under } P^\delta_T \ \xrightarrow{d}\ \chi^2(M_d, \nu_{j\mapsto i}),$$

the central and non-central chi-square distributions, with $\nu_{j\mapsto i} = \delta^{\mathsf T}\bar I_{11}\,\delta \ge 0$ and $\bar I_{11} = I_{11} - I_{10} I_{00}^{-1} I_{01}$ for the blocks of $I$.

## Expansion

Without regularization, Wilks' theorem gives the chi-square limits through asymptotic normality of the maximum-likelihood estimator; the $\ell_1$ penalty biases the estimates so that normality fails. The correction $\mathcal B$ is the one-step Newton (de-sparsifying) adjustment: a quadratic expansion of $\ell$ around each penalized estimate shows that adding $-\dot\ell^{\mathsf T}\ddot\ell^{-1}\dot\ell$ recovers the log-likelihood at the unpenalized optimum to first order, after which the classical nested-model argument applies with $M_d$ degrees of freedom. The non-centrality estimator uses that a $\chi^2(q,\nu)$ variable has mean $q + \nu$.

## Sources

- B. Soleimani, P. Das, I. M. D. Karunathilake, S. E. Kuchinsky, J. Z. Simon, B. Babadi, "NLGC: Network localized Granger causality with application to MEG directional functional connectivity analysis", NeuroImage 260:119496 (2022), Section 4 (state-space model, Eqs (8), (19)–(22), Theorem 1 and Appendix B), <https://doi.org/10.1016/j.neuroimage.2022.119496>, PMCID PMC9435442.
