# Kendall's tau bridge function for the truncated Gaussian copula

**Truncated Gaussian copula model.** Let $u$ have a probability law on $\mathbb R^p$. Suppose that strictly increasing functions $f_1,\ldots,f_p:\mathbb R\to\mathbb R$ transform $u$ into a centred Gaussian vector $(f_1(u_1),\ldots,f_p(u_p))$ with positive semidefinite covariance matrix $\Sigma=(\sigma_{jk})$ and unit diagonal. The matrix may be singular.

Fix distinct coordinates $j,k$ and positive cutoffs $c_j,c_k$. For $\ell\in\{j,k\}$ put

$$x_\ell = \mathbf 1(u_\ell > c_\ell)\,u_\ell,\qquad \delta_\ell=f_\ell(c_\ell).$$

**Bridge identity.** Let $(x'_j,x'_k)$ be an independent copy of $(x_j,x_k)$. The [population Kendall tau-a](../../../../../Probability/nonparametric-survival/kendall-tau-a/kendall-tau.md) of the observed pair satisfies

$$\mathbb E\big[\operatorname{sign}(x_j-x'_j)\operatorname{sign}(x_k-x'_k)\big] = F(\sigma_{jk};\delta_j,\delta_k).$$

A tie in either coordinate contributes zero, including a tie at zero. For a latent correlation $\sigma\in[-1,1]$ the [bridge function](../../../../../Probability/statistical-estimation/kendall-s-tau-for-a-truncated-gaussian-copula/bridge.md) is

$$F(\sigma; \delta_j, \delta_k) = -2\,\Phi_4(-\delta_j, -\delta_k, 0, 0; \Sigma_{4a}) + 2\,\Phi_4(-\delta_j, -\delta_k, 0, 0; \Sigma_{4b}),$$

where $\Phi_4(\cdot\,; \Sigma_4)$ is the cdf of a centred four-dimensional normal with correlation matrix $\Sigma_4$,

$$\Sigma_{4a} = \begin{pmatrix} 1 & 0 & \tfrac{1}{\sqrt2} & -\tfrac{\sigma}{\sqrt2} \\ 0 & 1 & -\tfrac{\sigma}{\sqrt2} & \tfrac{1}{\sqrt2} \\ \tfrac{1}{\sqrt2} & -\tfrac{\sigma}{\sqrt2} & 1 & -\sigma \\ -\tfrac{\sigma}{\sqrt2} & \tfrac{1}{\sqrt2} & -\sigma & 1 \end{pmatrix}, \qquad \Sigma_{4b} = \begin{pmatrix} 1 & \sigma & \tfrac{1}{\sqrt2} & \tfrac{\sigma}{\sqrt2} \\ \sigma & 1 & \tfrac{\sigma}{\sqrt2} & \tfrac{1}{\sqrt2} \\ \tfrac{1}{\sqrt2} & \tfrac{\sigma}{\sqrt2} & 1 & \sigma \\ \tfrac{\sigma}{\sqrt2} & \tfrac{1}{\sqrt2} & \sigma & 1 \end{pmatrix}.$$

**Sample form.** For an i.i.d. sample $(x_{j1},x_{k1}),\ldots,(x_{jn},x_{kn})$ of size $n\ge 2$, let

$$\hat\tau_{jk} = \frac{2}{n(n-1)} \sum_{1 \le i < i' \le n} \operatorname{sign}(x_{ji} - x_{ji'})\, \operatorname{sign}(x_{ki} - x_{ki'}).$$

Equivalently, $\mathbb E(\hat\tau_{jk})=F(\sigma_{jk};\delta_j,\delta_k)$, where the expected sample tau-a equals the population tau-a (`ProbabilityTheory.integral_sampleKendallTau`).

## Remarks

The source's claims beyond the statement above. For fixed finite thresholds, $F$ is strictly increasing in $\sigma$ on $(-1,1)$, so it has an inverse on its image (`strictMonoOn_bridge`).

**Estimator.** The zero probability is $P(x_j=0)=\Phi(\delta_j)$, with $\Phi$ the standard normal cdf (`IsCopulaLaw.prob_zero`). Let $n_{0j}$ count the exact zeros among the $n$ observations of coordinate $j$. For $0<n_{0j}<n$, the [moment estimate](../../../../../Probability/statistical-estimation/kendall-s-tau-for-a-truncated-gaussian-copula/threshold-estimate.md) is $\hat\delta_j=\Phi^{-1}(n_{0j}/n)$; neither extreme count gives a finite estimate. Given finite estimates for both coordinates, the [pairwise fit](../../../../../Probability/statistical-estimation/fitting-the-pairwise-truncated-gaussian-bridge/is-pair-fit.md) minimises

$$\big(F(\sigma;\hat\delta_j,\hat\delta_k)-\hat\tau_{jk}\big)^2\qquad(-1\le\sigma\le 1).$$

Uniqueness on this closed interval is a separate assertion (`existsUnique_bridge_leastSquares`). The fit is an exact inverse only for attainable values of $\hat\tau_{jk}$. The [matrix fitting procedure](../../../../../Probability/statistical-estimation/fitting-the-pairwise-truncated-gaussian-bridge/README.md) projects the elementwise estimates to a nearest positive semidefinite correlation matrix in Frobenius distance before sparse inverse-covariance estimation by neighbourhood selection or graphical lasso.

**Classical Gaussian copula limit.** The following limit is a separate statement, not attributed here to the cited paper. For fixed $\sigma\in[-1,1]$, as both latent cutoffs tend independently to $-\infty$, the bridge tends to $\tfrac{2}{\pi}\arcsin\sigma$ (`tendsto_bridge_no_truncation` in `WantedExt.Probability.TruncatedGaussianCopulaWanted`).

## Sources

- G. Yoon, I. Gaynanova, C. L. Müller, "Microbial Networks in SPRING - Semi-parametric Rank-Based Correlation and Partial Correlation Estimation for Quantitative Microbiome Data", Frontiers in Genetics 10:516 (2019), Section 2 (Definitions 1–2, Theorem 1, Remark 1, moment estimator of the thresholds), <https://doi.org/10.3389/fgene.2019.00516> (PMC6563871).
