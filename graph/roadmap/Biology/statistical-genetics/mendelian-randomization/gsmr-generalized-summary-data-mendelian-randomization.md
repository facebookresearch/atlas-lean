# Generalized summary-data-based Mendelian randomization (GSMR)

**Population model.** Let $z_1, \dots, z_m$, $m \ge 1$, be SNPs with genotypes $G_1, \dots, G_m$, an exposure $x$ and an outcome $y$ in a population with probability measure $\nu$, and let $y = \alpha + b_{xy}x + u$ be a linear decomposition with square-integrable variables. Suppose that the outcome under interventions on the exposure and on the SNPs changes by $b_{xy}$ per unit of exposure, does not depend on the SNPs at fixed exposure (no pleiotropy), and agrees with the observed outcome; that each $G_j$ is square integrable with positive variance and independent of the residual $u$; and that the population marginal effects $\beta_{zx(j)} = \operatorname{cov}(G_j, x)/\operatorname{var}(G_j)$ are nonzero, with $\beta_{zy(j)} = \operatorname{cov}(G_j, y)/\operatorname{var}(G_j)$.

**Summary data.** The GWAS estimates $\hat b_{zx(j)}$ and $\hat b_{zy(j)}$ come from independent samples, are square integrable and unbiased for $\beta_{zx(j)}$ and $\beta_{zy(j)}$, with sampling variances $\operatorname{var}(\hat b_{zx(j)})$ and $\operatorname{var}(\hat b_{zy(j)})$, and for $i \ne j$ their sampling covariances are $r_{ij}\sqrt{\operatorname{var}(\hat b_{zx(i)})\operatorname{var}(\hat b_{zx(j)})}$ and $r_{ij}\sqrt{\operatorname{var}(\hat b_{zy(i)})\operatorname{var}(\hat b_{zy(j)})}$, where the LD matrix $(r_{ij})$ from a reference panel is positive semidefinite with unit diagonal. For an observed record with nonzero estimates, the single-SNP [ratio estimates](ratio-estimate.md) are $\hat b_{xy(j)} = \hat b_{zy(j)} / \hat b_{zx(j)}$, and $V$ is the delta-method matrix with entries

$$V_{ii} = \hat b_{xy(i)}^2\left(\frac{\operatorname{var}(\hat b_{zx(i)})}{\hat b_{zx(i)}^2} + \frac{\operatorname{var}(\hat b_{zy(i)})}{\hat b_{zy(i)}^2} - \frac{\operatorname{var}(\hat b_{zx(i)})^2}{\hat b_{zx(i)}^4}\right),$$

$$V_{ij} = \frac{r_{ij}\sqrt{\operatorname{var}(\hat b_{zy(i)})\operatorname{var}(\hat b_{zy(j)})}}{\hat b_{zx(i)}\hat b_{zx(j)}} + \hat b_{xy(i)}\hat b_{xy(j)}\left(\frac{r_{ij}\sqrt{\operatorname{var}(\hat b_{zx(i)})\operatorname{var}(\hat b_{zx(j)})}}{\hat b_{zx(i)}\hat b_{zx(j)}} - \frac{\operatorname{var}(\hat b_{zx(i)})\operatorname{var}(\hat b_{zx(j)})}{\hat b_{zx(i)}^2 \hat b_{zx(j)}^2}\right) \quad (i \ne j),$$

evaluated at the observed estimates and assumed positive semidefinite and invertible. The *working approximation* $W$ is the Gaussian law on $\mathbb{R}^m$ with mean vector $(\beta_{zy(j)}/\beta_{zx(j)})_j$ and covariance $V$. The GSMR estimate of a vector $\boldsymbol b$ is $\hat b_{xy}(\boldsymbol b) = (\mathbf 1^\top V^{-1}\mathbf 1)^{-1}\,\mathbf 1^\top V^{-1}\boldsymbol b$, its working variance is $(\mathbf 1^\top V^{-1}\mathbf 1)^{-1}$, $z(\boldsymbol b) = \hat b_{xy}(\boldsymbol b)/\sqrt{(\mathbf 1^\top V^{-1}\mathbf 1)^{-1}}$ and $T_{\mathrm{GSMR}}(\boldsymbol b) = \hat b_{xy}(\boldsymbol b)^2 (\mathbf 1^\top V^{-1}\mathbf 1)$.

**Statement.**

1. Every population ratio $\beta_{zy(j)}/\beta_{zx(j)}$ equals $b_{xy}$.
2. Under $W$ the vector of coordinates is Gaussian, with every mean equal to $b_{xy}$ and covariance matrix $V$.
3. For the observed ratio vector $\hat{\boldsymbol b}_{xy}$, $c = \hat b_{xy}(\hat{\boldsymbol b}_{xy})$ minimizes $(\hat{\boldsymbol b}_{xy} - c\mathbf 1)^\top V^{-1}(\hat{\boldsymbol b}_{xy} - c\mathbf 1)$.
4. $(\mathbf 1^\top V^{-1}\mathbf 1)^{-1} > 0$, and under $W$ the estimate has mean $b_{xy}$ and variance $(\mathbf 1^\top V^{-1}\mathbf 1)^{-1}$.
5. If $b_{xy} = 0$, then under $W$ the statistic $z$ has law $N(0, 1)$ and $T_{\mathrm{GSMR}} = z^2$ has the law of the square of an $N(0, 1)$ variable, the $\chi^2_1$ law.

These laws hold in the working approximation $W$; they are not the exact sampling law of the estimator that re-evaluates $V$ at each random summary record.

## Sources

- Z. Zhu, Z. Zheng, F. Zhang et al., "Causal associations between risk factors and common diseases inferred from GWAS summary data", Nature Communications (2018), Methods ("The GSMR method", "Removal of pleiotropic SNPs by HEIDI-outlier", "Multi-trait conditional GWAS analysis using summary data"), <https://doi.org/10.1038/s41467-017-02317-2> (PMC5768719). The source states the working approximation as $N(\mathbf 1 b_{xy}, V)$, with the entries of $V$ written in the population effects; the approximation $W$ above takes the vector of population single-SNP ratios as its mean and evaluates $V$ at the observed estimates.
