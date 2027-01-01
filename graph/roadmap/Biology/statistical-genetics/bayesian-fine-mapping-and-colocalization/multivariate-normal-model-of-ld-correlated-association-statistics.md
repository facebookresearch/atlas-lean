# Multivariate normal model of LD-correlated association statistics

Let $n \ge 1$ individuals be typed at $m$ SNPs, with an $n \times m$ genotype matrix $X$ whose columns $x_1, \dots, x_m \in \mathbb R^n$ are standardized: $\mathbf 1^\top x_i = 0$ and $x_i^\top x_i = n$. Let $\Sigma$ be the $m \times m$ matrix of pairwise SNP correlations (linkage disequilibrium), $\Sigma_{ij} = x_i^\top x_j / n$, and write $r_{ij} = \Sigma_{ij}$. Let $\sigma > 0$ and $\mu \in \mathbb R$, and let $e$ be a random vector in $\mathbb R^n$ with law $N(0, \sigma^2 I_n)$ under a probability measure. For a phenotype $y \in \mathbb R^n$, the marginal association statistic of SNP $i$ is $S_i = \sqrt n\, \hat\beta_i/\sigma$, with $\hat\beta_i = x_i^\top y/(x_i^\top x_i) = x_i^\top y/n$. The laws below are exact for every $n \ge 1$.

1. **Single causal SNP.** Let $c$ be a SNP, $\beta_c \in \mathbb R$ and $y = \mu \mathbf 1 + \beta_c x_c + e$, with noncentrality $\lambda_c = \sqrt n\, \beta_c/\sigma$. Then $S_c \sim N(\lambda_c, 1)$, and for all SNPs $i$ and $j$, $\operatorname{Cov}(S_i, S_j) = \Sigma_{ij}$ and

    $$(S_i, S_j)^\top \sim N\bigl((\lambda_i, \lambda_j)^\top, \begin{pmatrix} 1 & r_{ij} \\ r_{ij} & 1 \end{pmatrix}\bigr),$$

    where $\lambda_i = \Sigma_{ic}\lambda_c$, the mean of $S_i$, is the noncentrality of SNP $i$; this law is degenerate when $i = j$. Hence if SNP $i$ is the causal SNP $c$, then $\lambda_j = r_{ij}\lambda_i$ for every SNP $j$.

2. **Signed effect configurations.** Let $c \in \{-1,0,1\}^m$ encode the relative signs of the effects, and let $\lambda \in \mathbb R$ be a common signed scale. Set $\beta_i = \lambda\sigma c_i/\sqrt n$ and $y = \mu\mathbf 1 + X\beta + e$. Then the scaled effects are $\sqrt n\,\beta_i/\sigma = \lambda c_i$, and

    $$S \sim N(\lambda\, \Sigma c,\ \Sigma). \tag{1}$$

3. **Random effect sizes.** Let $\Sigma_c$ be a positive semidefinite $m \times m$ matrix, let $\Lambda$ be a random vector in $\mathbb R^m$ with law $N(0, \Sigma_c)$, independent of $e$, and let $y = \mu \mathbf 1 + X\beta + e$ with $\beta_i = \sigma \Lambda_i/\sqrt n$, so that $\Lambda$ is the vector of causal noncentralities. Then the induced noncentrality is $\Sigma \Lambda \sim N(0, \Sigma \Sigma_c \Sigma)$ and

    $$S \sim N\bigl(0,\ \Sigma + \Sigma \Sigma_c \Sigma\bigr).$$

## Remarks

The source's claims beyond the statement above. For a fixed causal configuration, the source uses a diagonal $\Sigma_c$ with prior variance $\tau^2>0$ at causal SNPs and a small $\epsilon>0$ at the other SNPs (Materials and Methods, Eq. (3) and the display after it).

## Expansion

With fixed effects, the covariance of $S$ is $\Sigma$ and the mean is $\lambda_c\Sigma_{\cdot c}$ in item 1 and $\lambda\Sigma c$ in item 2. In item 3, the independent Gaussian mean $\Sigma\Lambda$ adds covariance $\Sigma\Sigma_c\Sigma$. The diagonal example is nonsingular because all its diagonal entries are positive; the theorem does not require nonsingularity.

## Sources

- F. Hormozdiari, E. Kostem, E. Y. Kang, B. Pasaniuc and E. Eskin, *Identifying causal variants at loci with multiple signals of association*, Genetics 198 (2014), 497–508, <https://doi.org/10.1534/genetics.114.167908>, PMCID PMC4196608 (Materials and Methods, equations (1) and (3)) (not read; unverified). Materials and Methods, "Data-generating model for fine-mapping studies" for the known-$\sigma$ marginal and covariance formulas; Eq. (1) and the displays after Eq. (3) for the multi-SNP models. The source uses an estimated residual scale in its association statistic and a normal approximation for large samples. The exact joint laws for known $\sigma$, including the positive semidefinite prior case, are stated by `hasLaw_associationStatistics`.
