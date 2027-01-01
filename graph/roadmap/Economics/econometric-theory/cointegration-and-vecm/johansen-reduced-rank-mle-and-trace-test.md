# Johansen reduced-rank MLE and likelihood-ratio trace test for cointegration

In a Gaussian vector error-correction model, maximizing the likelihood under the cointegrating-rank restriction $\operatorname{rank}(\Pi) \le r$ reduces to a canonical-correlation generalized eigenvalue problem, and the trace and maximum-eigenvalue statistics test the cointegrating rank via non-standard Brownian functionals.

Let $p\ge2$, $k\ge1$ and $T\ge1$ be integers. Condition on the initial values of the series $X_t\in\mathbb R^p$. Write $\Delta X_t=X_t-X_{t-1}$, with level coefficient $\Pi$ and short-run coefficients $\Gamma_j$ as in the [VECM and residual moment definitions](vecm-residual-moments-and-canonical-roots.md).

Consider the Gaussian $p$-dimensional $\mathrm{VECM}(k)$ of the [Granger representation theorem](granger-representation-theorem-vecm.md) with no constant or deterministic trend and i.i.d. innovations $\varepsilon_t \sim \mathcal{N}(0, \Sigma)$ ($\Sigma \succ 0$) over $t = 1, \dots, T$. Regressing $\Delta X_t$ and $X_{t-1}$ separately on the lagged differences $(\Delta X_{t-1}, \dots, \Delta X_{t-k+1})$ produces residual vectors $R_{0t}, R_{1t} \in \mathbb{R}^p$ and product-moment matrices $S_{ij} = T^{-1} \sum_{t=1}^{T} R_{it} R_{jt}^\top$ ($i, j \in \{0, 1\}$), with $S_{00}, S_{11} \succ 0$.

Let $1 > \hat{\lambda}_1 \ge \dots \ge \hat{\lambda}_p \ge 0$ be the ordered eigenvalues solving

$$
\det\bigl(\lambda S_{11} - S_{10} S_{00}^{-1} S_{01}\bigr) = 0,
$$

with corresponding eigenvectors $\hat{v}_1, \dots, \hat{v}_p$ normalized by $\hat{V}^\top S_{11} \hat{V} = I_p$.

Write $\hat V=(\hat v_1,\dots,\hat v_p)$ and let $I_p$ be the identity matrix. The rank bound $r$ ranges from $0$ to $p$ for estimation and from $0$ to $p-1$ for testing. The $r$-dimensional fitted space contains the row space of a maximizing $\Pi$; no uniqueness is asserted at ties. At $r=0$ it is the zero space and the empty sum is zero.

For the limit law, keep $p,k$ fixed as $T\to\infty$ and impose the root condition of the Granger representation theorem. Factor the true $\Pi=\alpha\beta^\top$ with both factors of column rank $r$. Let $\alpha_\perp,\beta_\perp$ be bases of the respective orthogonal complements and $\Gamma=I_p-\sum_{j=1}^{k-1}\Gamma_j$. At $r=0$ use empty factors and $I_p$ for both bases.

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

    where $B$ is a standard $(p - r)$-dimensional Brownian motion and stochastic integrals are taken in the Itô sense.

## Depends on

- [Granger representation theorem and vector error-correction equivalence](granger-representation-theorem-vecm.md)
- [VECM residual moments and canonical roots](vecm-residual-moments-and-canonical-roots.md)
- [Likelihood-ratio statistic](../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/lrt-statistic.md)
- [Multidimensional Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)
- [Itô integral in mean square](../../../Probability/stochastic-calculus/it-integral/ito-integral-l2.md)

## Proof depends on

- [Granger representation theorem and vector error-correction equivalence](granger-representation-theorem-vecm.md)
- [Functional CLT for martingale difference arrays in D(\[0,1\])](../../../Probability/central-limit-theorems/aldous-s-tightness-criterion-and-the-functional/tendsto-in-distribution-array-step-proce.md)
- [Log-density of the multivariate Gaussian](../../../Probability/linear-models-multivariate/gaussian-maximum-likelihood/log-multivariate-gaussian-pdfreal.md)
- [Frisch–Waugh–Lovell, block residualized form](../../../Probability/linear-models-multivariate/frisch-waugh-lovell-theorem/frisch-waugh-lovell-block-residual.md)
- [Log-determinant trace inequality](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/log-determinant-trace-inequality/log-det-mul-le-trace.md)
- [Cauchy interlacing for generalized eigenvalues](../../../LinearAlgebra/eigenvalues-and-canonical-forms/generalized-eigenvalues-of-max-and-min-matrices/cauchy-interlacing-for-generalized-eigenvalues/generalized-eigenvalue-interlacing.md)
- [Birkhoff pointwise ergodic theorem (ergodic case)](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [The Itô integral is well defined](../../../Probability/stochastic-calculus/it-integral/tendsto-to-l2-ito-integral.md)
- [Continuous mapping theorem on a Polish space](../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous-2.md)

## Expansion

- The Gaussian profile likelihood for a fixed cointegrating space, including the maximizing short-run coefficients, loading matrix, innovation covariance and the determinant quotient for that space.
- The joint weak limit of the lagged-level second moment $T^{-1}\beta_\perp^\top S_{11}\beta_\perp$ and the level–innovation product $T^{-1}\sum_{t=1}^T\beta_\perp^\top R_{1t}\varepsilon_t^\top$, with the covariance normalization of the Brownian integrals.
- The positive limits of the first $r$ canonical roots as squared population canonical correlations and the joint limiting law of $T\hat\lambda_{r+1},\ldots,T\hat\lambda_p$.

## Sources

- Søren Johansen, "Statistical analysis of cointegration vectors", *Journal of Economic Dynamics and Control* 12(2–3):231–254, 1988, [doi:10.1016/0165-1889(88)90041-3](https://doi.org/10.1016/0165-1889(88)90041-3), Sections 2–4 (Theorems 1–3, pp. 233–246).
- Søren Johansen, "Estimation and Hypothesis Testing of Cointegration Vectors in Gaussian Vector Autoregressive Models", *Econometrica* 59(6):1551–1580, 1991, [doi:10.2307/2938278](https://doi.org/10.2307/2938278), Theorems 2.1–2.2 and Section 4 (pp. 1554–1566).
