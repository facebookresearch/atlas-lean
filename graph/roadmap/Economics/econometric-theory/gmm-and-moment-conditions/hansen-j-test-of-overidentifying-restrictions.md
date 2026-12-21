# Hansen's J-test of overidentifying moment restrictions

When an overidentified GMM model ($m > k$) is estimated with an efficient weighting matrix $\hat{\Omega}_n^{-1} \xrightarrow{p} \Omega^{-1}$, the scaled minimized GMM criterion $J_n$ converges in distribution to $\chi^2_{m - k}$ under valid moment restrictions.

Assume the hypotheses of [asymptotic normality](gmm-asymptotic-normality.md) and [optimal weighting](hansen-optimal-weighting-and-efficiency-bound.md) with $m > k$ (strictly overidentified), $\hat{\Omega}_n \xrightarrow{p} \Omega \succ 0$, and let $\hat{\theta}_n$ be the efficient GMM estimator minimizing $\bar{g}_n(\theta)^\top \hat{\Omega}_n^{-1} \bar{g}_n(\theta)$. Define **Hansen's overidentification statistic**

$$
J_n = n\,\bar{g}_n(\hat{\theta}_n)^\top \hat{\Omega}_n^{-1} \bar{g}_n(\hat{\theta}_n).
$$

**Theorem (Hansen 1982, Lemma 4.2).** Under the null hypothesis $\mathbb{E}[g(W_i, \theta_0)] = 0$,

$$
J_n \xrightarrow{d} \chi^2_{m - k}.
$$

**Proof sketch.** Substituting the efficient first-order expansion of $\sqrt{n}(\hat{\theta}_n - \theta_0)$ into the Taylor expansion of $\sqrt{n}\bar{g}_n(\hat{\theta}_n)$ yields

$$
\Omega^{-1/2} \sqrt{n}\,\bar{g}_n(\hat{\theta}_n) = M \Omega^{-1/2} \sqrt{n}\,\bar{g}_n(\theta_0) + o_p(1),
$$

where $M$ is the symmetric idempotent projection matrix of rank $m - k$ defined by

$$
M = I_m - \Omega^{-1/2} G \bigl(G^\top \Omega^{-1} G\bigr)^{-1} G^\top \Omega^{-1/2}.
$$

Because $\Omega^{-1/2}\sqrt{n}\bar{g}_n(\theta_0)$ converges in distribution to $Z \sim \mathcal{N}(0, I_m)$, continuous mapping, Slutsky, and the chi-square projection law give $J_n \xrightarrow{d} Z^\top M Z \sim \chi^2_{m - k}$.

## Depends on

- [Asymptotic normality of the generalized method of moments estimator](gmm-asymptotic-normality.md)
- [Hansen optimal GMM weighting matrix and asymptotic efficiency bound](hansen-optimal-weighting-and-efficiency-bound.md)

## Proof depends on

- [Hansen optimal GMM weighting matrix and asymptotic efficiency bound](hansen-optimal-weighting-and-efficiency-bound.md)
- [Chi-square law of the Gaussian projection statistic](../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/map-gauss-proj-stat-multivariate-gaussia.md)
- [Continuous mapping theorem, integral form](../../../Probability/convergence-of-measures/continuous-mapping-theorem/continuous-mapping.md)
- [Slutsky's theorem (product form)](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/mul-of-tendsto-in-measure-const.md)

## Sources

- Lars Peter Hansen, "Large Sample Properties of Generalized Method of Moments Estimators", *Econometrica* 50(4):1029–1054, 1982, [doi:10.2307/1912775](https://doi.org/10.2307/1912775), Lemma 4.2 (pp. 1049–1050).
- Whitney K. Newey and Daniel McFadden, "Chapter 36: Large sample estimation and hypothesis testing", *Handbook of Econometrics*, Vol. 4, Elsevier, 1994, pp. 2111–2245, [doi:10.1016/S1573-4412(05)80005-4](https://doi.org/10.1016/S1573-4412(05)80005-4), Section 9.5 (pp. 2229–2231).
