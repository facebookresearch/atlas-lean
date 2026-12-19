# Fixed-effects meta-analysis of correlated effect estimates

**Setting.** Let $\hat\beta = (\hat\beta_1, \dots, \hat\beta_T)^\top$, with $T \ge 1$, be a real vector of observed estimates and let $\Omega$ be a real symmetric positive definite matrix of size $T \times T$. The summary is a deterministic function of these inputs; the moment and distribution statements below specify when $\Omega$ is the covariance matrix of a random vector of estimates.

**Estimator.** The fixed-effects summary of $\hat\beta$ is the pair $(\hat\beta_{\mathrm{FE}}, V_{\mathrm{FE}})$ formed by the generalized-least-squares estimate of the common mean in the one-column model whose design is the vector of ones $\mathbf{1}$, and by the reciprocal of the total precision $d = \mathbf{1}^\top \Omega^{-1}\mathbf{1}$:

$$\hat\beta_{\mathrm{FE}} = \frac{\mathbf{1}^\top \Omega^{-1}\hat\beta}{\mathbf{1}^\top \Omega^{-1}\mathbf{1}}, \qquad V_{\mathrm{FE}} = \frac{1}{\mathbf{1}^\top \Omega^{-1}\mathbf{1}} .$$

With $w = \Omega^{-1}\mathbf{1}$, the vector of row sums of $\Omega^{-1}$, the total precision $d = \sum_t w_t$ is positive and $\hat\beta_{\mathrm{FE}} = \sum_t w_t \hat\beta_t / d$, even when some $w_t$ are not positive ([precision row-sum formula](../../correlated-fixed-effect-summary-eq-row-s.md)).

## Related topics

- If the coordinates of $\hat\beta$ are square-integrable random variables, all with mean $\beta$ and with covariance matrix $\Omega$, then $\hat\beta_{\mathrm{FE}}$ has mean $\beta$ and variance $V_{\mathrm{FE}}$ ([mean and variance](../../correlated-fixed-effect-summary-moments.md)).
- For every weight vector $c$ with $\sum_t c_t = 1$, $c^\top \Omega c \ge V_{\mathrm{FE}}$, with equality exactly when $c = \Omega^{-1}\mathbf{1} / (\mathbf{1}^\top \Omega^{-1}\mathbf{1})$, the weights of $\hat\beta_{\mathrm{FE}}$ ([minimum-variance weights](../../correlated-fixed-effect-summary-blue.md)); under the common-mean and covariance assumptions of the preceding item, this gives the best linear unbiased estimator of $\beta$.
- If $\hat\beta \sim \mathcal{N}(\beta\mathbf{1}, \Omega)$, then $\hat\beta_{\mathrm{FE}} \sim \mathcal{N}(\beta, V_{\mathrm{FE}})$ ([Gaussian law](../../has-law-correlated-fixed-effect-summary.md)), and under $\beta = 0$ the ratio $\hat\beta_{\mathrm{FE}} / \sqrt{V_{\mathrm{FE}}}$ is standard normal ([null law](../../has-law-correlated-fixed-effect-summary-2.md)).
- At every observed $\hat\beta$, the Gaussian density with mean $b\mathbf{1}$ and covariance $\Omega$ is strictly larger at $b = \hat\beta_{\mathrm{FE}}$ than at any other $b$, so $\hat\beta_{\mathrm{FE}}$ is the unique maximum-likelihood estimate of $\beta$ ([maximum likelihood](../../correlated-fixed-effect-summary-mle.md)).
- When $\Omega$ is diagonal, $\hat\beta_{\mathrm{FE}}$ is the average with the [inverse-variance weights](../../../../../../Probability/hypothesis-testing/meta-analysis/inverse-variance-weights.md) and $V_{\mathrm{FE}} = (\sum_t \Omega_{tt}^{-1})^{-1}$ ([diagonal covariance](../../correlated-fixed-effect-summary-diagonal.md)).

- [Positive working variances](../../exists-working-variances-iff.md): positive working variances reproduce both components of the summary for every observed vector exactly when every row sum of $\Omega^{-1}$ is strictly positive. This does not assert independence.

## Sources

- J. H. Sul, B. Han, C. Ye, T. Choi and E. Eskin, "Effectively identifying eQTLs from multiple tissues by combining mixed model and meta-analytic approaches", PLoS Genetics 9 (2013), e1003491, Materials and Methods (Equations (3), (4), (5) and (7), "Accounting for covariance of effect size estimates"), <https://doi.org/10.1371/journal.pgen.1003491>, PMCID PMC3681686.
