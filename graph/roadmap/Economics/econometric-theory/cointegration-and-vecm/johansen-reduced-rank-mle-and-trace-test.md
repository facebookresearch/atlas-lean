# Johansen reduced-rank MLE and likelihood-ratio trace test for cointegration

In a Gaussian vector error-correction model, maximizing the likelihood under the cointegrating-rank restriction $\operatorname{rank}(\Pi) \le r$ reduces to a canonical-correlation generalized eigenvalue problem, and the trace and maximum-eigenvalue statistics test the cointegrating rank via non-standard Brownian functionals.

Consider the Gaussian $p$-dimensional $\mathrm{VECM}(k)$ of the [Granger representation theorem](granger-representation-theorem-vecm.md) with no constant or deterministic trend and i.i.d. innovations $\varepsilon_t \sim \mathcal{N}(0, \Sigma)$ ($\Sigma \succ 0$) over $t = 1, \dots, T$. Regressing $\Delta X_t$ and $X_{t-1}$ separately on the lagged differences $(\Delta X_{t-1}, \dots, \Delta X_{t-k+1})$ produces residual vectors $R_{0t}, R_{1t} \in \mathbb{R}^p$ and product-moment matrices $S_{ij} = T^{-1} \sum_{t=1}^{T} R_{it} R_{jt}^\top$ ($i, j \in \{0, 1\}$), with $S_{00}, S_{11} \succ 0$.

Let $1 > \hat{\lambda}_1 \ge \dots \ge \hat{\lambda}_p \ge 0$ be the ordered eigenvalues solving

$$
\det\bigl(\lambda S_{11} - S_{10} S_{00}^{-1} S_{01}\bigr) = 0,
$$

with corresponding eigenvectors $\hat{v}_1, \dots, \hat{v}_p$ normalized by $\hat{V}^\top S_{11} \hat{V} = I_p$.

**Theorem (Johansen 1988; 1991, Theorems 2.1–2.2).**

1. **Reduced-rank MLE:** Under $H(r) : \operatorname{rank}(\Pi) \le r$, the maximum likelihood estimator of the cointegrating space is spanned by $\hat{\beta} = (\hat{v}_1, \dots, \hat{v}_r)$, with maximized concentrated log-likelihood (up to an additive constant)

    $$
    \ell_{\max}(r) = -\frac{T}{2} \log \det S_{00} - \frac{T}{2} \sum_{i=1}^{r} \log(1 - \hat{\lambda}_i).
    $$

2. **Trace and max-eigenvalue LR tests:** The likelihood-ratio statistics testing $H(r)$ against $H(p)$ (trace) and against $H(r + 1)$ (max-eigenvalue) are

    $$
    \mathrm{LR}_{\mathrm{trace}}(r) = -T \sum_{i=r+1}^{p} \log(1 - \hat{\lambda}_i), \qquad \mathrm{LR}_{\max}(r) = -T \log(1 - \hat{\lambda}_{r+1}).
    $$

    When the true cointegrating rank is exactly $r$ and $\{X_t\}$ is $I(1)$ ($\alpha_\perp^\top \Gamma \beta_\perp$ nonsingular) with no constant or trend, $\mathrm{LR}_{\mathrm{trace}}(r)$ converges in distribution to the trace of the $(p - r)$-dimensional Dickey–Fuller matrix functional

    $$
    \operatorname{tr}\left\{ \left(\int_0^1 B(u) dB(u)^\top\right)^\top \left(\int_0^1 B(u) B(u)^\top\, du\right)^{-1} \left(\int_0^1 B(u) dB(u)^\top\right) \right\},
    $$

    where $B$ is a standard $(p - r)$-dimensional Brownian motion.

## Depends on

- [Granger representation theorem and vector error-correction equivalence](granger-representation-theorem-vecm.md)

## Proof depends on

- [Granger representation theorem and vector error-correction equivalence](granger-representation-theorem-vecm.md)
- [Functional CLT for martingale difference arrays in D(\[0,1\])](../../../Probability/central-limit-theorems/aldous-s-tightness-criterion-and-the-functional/tendsto-in-distribution-array-step-proce.md)

## Expansion

Decomposing Johansen's reduced-rank inference theorem into self-contained steps requires:

- **Concentrated Gaussian likelihood maximization:** concentrating out $\Gamma_1, \dots, \Gamma_{k-1}$, $\alpha(\beta) = S_{01}\beta(\beta^\top S_{11}\beta)^{-1}$, and $\Sigma(\beta)$ to prove that minimizing $\det \Sigma(\beta)$ reduces to the generalized eigenvalue problem $\det(\lambda S_{11} - S_{10} S_{00}^{-1} S_{01}) = 0$.
- **Separation of stationary and $I(1)$ directions:** rotating coordinates into $(\beta, \beta_\perp)$ to show that the $r$ largest eigenvalues $\hat{\lambda}_1, \dots, \hat{\lambda}_r$ converge to strictly positive canonical correlations while the $p - r$ smallest satisfy $T \hat{\lambda}_{r+1}, \dots, T \hat{\lambda}_p = O_p(1)$.
- **Weak convergence to stochastic integrals:** deriving the limit of $T^{-1} \sum_t (\beta_\perp^\top R_{1t}) \varepsilon_t^\top$ to the Itô integral $\int_0^1 B\, dB^\top$ via the martingale functional CLT.

## Sources

- Søren Johansen, "Statistical analysis of cointegration vectors", *Journal of Economic Dynamics and Control* 12(2–3):231–254, 1988, [doi:10.1016/0165-1889(88)90041-3](https://doi.org/10.1016/0165-1889(88)90041-3), Sections 2–4 (Theorems 1–3, pp. 233–246).
- Søren Johansen, "Estimation and Hypothesis Testing of Cointegration Vectors in Gaussian Vector Autoregressive Models", *Econometrica* 59(6):1551–1580, 1991, [doi:10.2307/2938278](https://doi.org/10.2307/2938278), Theorems 2.1–2.2 and Section 4 (pp. 1554–1566).
