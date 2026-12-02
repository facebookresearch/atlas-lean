# Genomic control inflation factor

**Definition.** Let $(\Omega, P)$ be a measure space with a [common-inflation model](../../../genomic-control/common-inflation-model.md): each marker $k$ has a null score $Z_k$ with law $\mathcal{N}(0, \lambda)$ under $P$, for one factor $\lambda > 0$. A genome-wide association scan observes at the markers $k$ of a finite set $s$ the 1-degree-of-freedom statistics $T_k = (Z_k + \mu_k)^2$, the squared $z$-scores, where $\mu_k$ is the association signal of marker $k$, a real function on $\Omega$ ($\mu_k = 0$ at a null marker). At a sample point $\omega$, the genomic control inflation factor is the median ratio

$$\hat\lambda(\omega) = \frac{\operatorname{median}(T_k(\omega) : k \in s)}{m_1}, \qquad m_1 = \bigl(\Phi^{-1}(3/4)\bigr)^2,$$

where $\Phi^{-1}$ is the standard normal quantile function and the median is the midpoint median: the middle statistic for an odd number of markers, the average of the two middle statistics for an even number, counting repeated values, and $0$ when $s$ is empty, so that then $\hat\lambda = 0$.

## Remarks

This median-based estimate of the inflation factor, and genomic control, which divides each statistic by it, are due to Devlin and Roeder (1999), who write the estimate as $\{\operatorname{median}(|Y_1|, \dots, |Y_n|)/0.675\}^2$ for the trend-test statistics $Y_i^2$, with $0.675 \approx \Phi^{-1}(3/4)$.

Under no association and no confounding, each $T_k \sim \chi^2_1$, whose median is $m_1 = (\Phi^{-1}(3/4))^2 \approx 0.4549$. Under the common-inflation model, population stratification or cryptic relatedness multiplies the null statistics by the common factor $\lambda$, so $T_k \approx \lambda\,\chi^2_1$ for null markers.

In GWAMA, each study's effect-estimate variance $V$ is inflated by $\hat\lambda$, and equivalently each 1-degree-of-freedom statistic $T_k = \hat\beta_k^2 / V_k$ is divided by $\hat\lambda$:

$$T_k^{\mathrm{GC}} = \frac{T_k}{\hat\lambda}, \qquad V^{\mathrm{GC}} = \hat\lambda\, V.$$

Before inverse-variance meta-analysis each study $i$ can be corrected by its own inflation factor, computed separately for directly genotyped and imputed markers ($\hat\lambda_{D_i}$, $\hat\lambda_{D_i^*}$), so that $V_{ij}^{\mathrm{GC}} = \hat\lambda_{K_i} V_{ij}$ with $K \in \{D, D^*\}$; a second, genome-wide factor computed in the same way from the meta-analysis statistics can then correct for residual between-study inflation.

If at most a small fraction of markers is truly associated, the median of the statistics $T_k$, $k \in s$, is a robust estimate of the median of the null law $\lambda\chi^2_1$, which is $\lambda m_1$; dividing by $\hat\lambda$ restores the nominal null distribution. The GWAMA formulation uses the raw median factor $\hat\lambda$ directly without stating a floor at $1$. With the floored factor $\max(\hat\lambda, 1)$ in place of $\hat\lambda$, dividing a statistic $T_k = \hat\beta_k^2 / V_k$ is still inflating its variance, $T_k / \max(\hat\lambda, 1) = \hat\beta_k^2 / (\max(\hat\lambda, 1)\, V_k)$, and no statistic with $V_k \ge 0$ is enlarged, as the declaration `div_medianRatio_eq` states. The median is preferred to the mean because a polygenic or strongly associated minority of markers moves it little. The correction assumes the inflation is uniform across markers; it over-corrects when inflation is due to true polygenic signal, which LD Score regression distinguishes from confounding (Bulik-Sullivan et al. 2015).

## Sources

- R. Mägi and A. P. Morris, "GWAMA: software for genome-wide association meta-analysis", BMC Bioinformatics 11 (2010), 288, Implementation ("Correcting for population structure"), <https://doi.org/10.1186/1471-2105-11-288>, PMCID PMC2893603.
- B. Devlin and K. Roeder, "Genomic control for association studies", Biometrics 55(4) (1999), 997–1004, Section 2.2.1 (p. 1000, the null model $Y_i^2/\lambda \sim \chi^2_1$; p. 1001, the robust estimate $\{\operatorname{median}(|Y_1|, \dots, |Y_n|)/0.675\}^2$ of $\lambda$), <https://doi.org/10.1111/j.0006-341x.1999.00997.x>.
- B. K. Bulik-Sullivan, P.-R. Loh, H. Finucane, S. Ripke et al., "LD Score regression distinguishes confounding from polygenicity in genome-wide association studies", Nature Genetics 47(3) (2015), 291–295, Abstract (polygenicity and confounding both inflate the test statistics; the LD Score regression intercept gives a more powerful and accurate correction factor than genomic control), <https://doi.org/10.1038/ng.3211>, PMCID PMC4495769.
