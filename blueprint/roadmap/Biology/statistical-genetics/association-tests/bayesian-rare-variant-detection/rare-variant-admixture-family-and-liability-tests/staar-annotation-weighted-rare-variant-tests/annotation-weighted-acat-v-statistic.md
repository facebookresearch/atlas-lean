# Annotation-weighted ACAT-V statistic

This page concerns the ACAT-V test of the STAAR framework, which combines Cauchy-transformed single-variant p-values of a rare-variant set. Each p-value is weighted both by the variant's minor allele frequency and by its rank under one functional annotation. The page asks how the resulting statistic is distributed when the set has no effect on the trait.

For $n$ subjects with trait $Y_i$ (mean $\mu_i$), covariates $X_i$ and genotypes $G_i = (G_{i1}, \dots, G_{ip})$ of a set of $p$ rare variants, consider $g(\mu_i) = \alpha_0 + X_i^\top \alpha + G_i^\top \beta$. Here $g$ is the link function (the identity for a continuous trait, the logit for a dichotomous trait), $\alpha_0$ is an intercept, and $\alpha$ and $\beta = (\beta_1, \dots, \beta_p)$ are vectors of regression coefficients. For related samples the model has an additional random effect $b \sim N(0, \sum_l \theta_l \Phi_l)$ with variance components $\theta_l$ and known covariance matrices $\Phi_l$. The test of $H_0 : \beta = 0$ uses the marginal scores $S_j = \sum_i G_{ij}(Y_i - \hat\mu_i)$, where $\hat\mu_i$ is the estimated mean of $Y_i$ computed under the null model.

Model the effects as $\beta_j = c_j \gamma_j$ with latent causal indicator $c_j$ (equal to $1$ when variant $j$ is causal and $0$ otherwise), $\pi_j = \mathbb{E}[c_j]$ and $|\gamma_j| \propto w_j = \mathrm{Beta}(\mathrm{MAF}_j; a_1, a_2)$. The weight $w_j$ is the density of the Beta distribution with parameters $a_1, a_2$ evaluated at the minor allele frequency $\mathrm{MAF}_j$ of variant $j$. Common choices are $a_1 = 1, a_2 = 25$, which upweights rarer variants, and $a_1 = a_2 = 1$, which gives all variants equal weight. For annotations $k = 0, \dots, K$ with values $A_{jk}$ across all $M$ sequenced variants, estimate

$$\hat\pi_{jk} = \frac{\operatorname{rank}(A_{jk})}{M}, \qquad \hat\pi_{j0} = 1,$$

where $\operatorname{rank}(A_{jk})$ is the rank of $A_{jk}$ among the values of annotation $k$ over all $M$ variants. A binary annotation therefore gives $\hat\pi_{jk} \in \{0, 1\}$. The annotation-$k$ ACAT-V statistic is

$$Q_{\mathrm{ACAT\text{-}V},k} = \overline{\hat\pi_{\cdot k} w^2 \mathrm{MAF}(1-\mathrm{MAF})}\, \tan\big((0.5 - p_{0,k})\pi\big) + \sum_{j=1}^{p'} \hat\pi_{jk} w_j^2 \mathrm{MAF}_j(1-\mathrm{MAF}_j) \tan\big((0.5 - p_j)\pi\big),$$

where the sum runs over the $p'$ variants with minor allele count above $10$, and $p_j$ is the single-variant p-value of $S_j$. The term $p_{0,k}$ is the annotation-weighted burden p-value of the variants with minor allele count at most $10$, that is, the p-value of $\big(\sum_j \hat\pi_{jk} w_j S_j\big)^2$ with the sum restricted to those variants. The bar denotes the average of $\hat\pi_{jk} w_j^2 \mathrm{MAF}_j(1-\mathrm{MAF}_j)$ over those variants.

**Theorem.** Under $H_0$, $Q_{\mathrm{ACAT\text{-}V},k}$ approximately Cauchy distributed, accounting for linkage disequilibrium among the variants.

## Depends on

- [Default SKAT variant weight from the Beta(1, 25) density](../../../skat-variance-component-test/beta-weight.md)
- [Annotation-weighted burden test statistic](annotation-weighted-burden-test-statistic.md)

## Proof depends on

None.

## Expansion

Writing $\beta_j = (1 - \pi_j)\delta_0 + \pi_j \gamma_j$ makes each variant a point mass at zero with probability $1 - \pi_j$. ACAT-V multiplies each Cauchy-transformed single-variant p-value by the factor $\pi_{jk} w_j^2$. The intercept annotation $k = 0$ recovers the conventional MAF-weighted ACAT-V test.

## Sources

- X. Li, Z. Li, H. Zhou et al., "Dynamic incorporation of multiple in silico functional annotations empowers rare variant association analysis of large whole-genome sequencing studies at scale", Nature Genetics 52 (2020), <https://doi.org/10.1038/s41588-020-0676-4> (PMC7483769). Online Methods, sections "Conventional variant-set tests" and "STAAR incorporating multiple functional annotations".
