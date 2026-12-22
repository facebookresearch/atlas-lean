# Gaussian data fission of GWAS summary statistics

**Model.** For population $k$ with $n_k\ge 1$ individuals, phenotype $y_k=X_k\beta_k+\epsilon_k$, $\epsilon_k\sim N(0,I_{n_k})$, and column-standardized genotypes $X_k$, the [marginal least-squares estimates](../marginal-estimate.md) are

$$
\hat\beta_k=\frac{X_k^\top y_k}{n_k}\sim N\Bigl(D_k\beta_k,\ \frac{D_k}{n_k}\Bigr),\qquad D_k=\frac{X_k^\top X_k}{n_k}.
$$

**Data fission.** If $X\sim N(\mu,\Sigma)$ in $\mathbb R^d$, $Z\sim N(0,\Sigma)$ is drawn independently, and $\tau>0$, then $f(X)=X+\tau Z$ and $g(X)=X-\tau^{-1}Z$ are independent with $f(X)\sim N(\mu,(1+\tau^2)\Sigma)$ and $g(X)\sim N(\mu,(1+\tau^{-2})\Sigma)$.

**Pseudo-GWAS subsampling.** Applied to $\hat\beta_k$, with $G\sim N(0,I)$ drawn independently of $\hat\beta_k$,

$$
\tilde\beta_k^{\rm train}=\hat\beta_k+\sqrt{\frac{n_{k,\rm tune}}{n_{k,\rm train}n_k}}\,D_k^{1/2}G,\qquad
\tilde\beta_k^{\rm tune}=\hat\beta_k-\sqrt{\frac{n_{k,\rm train}}{n_{k,\rm tune}n_k}}\,D_k^{1/2}G,
$$

where $n_{k,\rm train}=n_k/(1+\tau^2)$, $n_{k,\rm tune}=n_k\tau^2/(1+\tau^2)$ (so $\tau^2=n_{k,\rm tune}/n_{k,\rm train}$). These are independent, with laws $N(D_k\beta_k,D_k/n_{k,\rm train})$ and $N(D_k\beta_k,D_k/n_{k,\rm tune})$; the two sizes are positive and sum to $n_k$.

**LD mismatch.** If $D_k$ is replaced in the perturbations by a positive semidefinite reference $D_k^{\rm ref}$, the training and tuning residuals have cross-covariance $(D_k-D_k^{\rm ref})/n_k$ instead of $0$.

## Expansion

Statement prerequisites:

- [Marginal least-squares estimate of a marker effect](../marginal-estimate.md)

Proof prerequisites:

- [Covariances of linear functionals of a Gaussian vector](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/covariance-inner-of-map-eq.md)

## Sources

- Xu L, Dong Y, Zeng X, Bian Z, Zhou G, Guan L, Zhao H. MIXPRS enables multi-population and multi-method polygenic risk scores using summary statistics. *Nature Genetics* (2026). <https://doi.org/10.1038/s41588-026-02637-4>. PMCID: PMC13364660. Methods, Step 1 (Theorem 1 on data fission; ideal and practical pseudo-GWAS subsampling; LD pruning).
