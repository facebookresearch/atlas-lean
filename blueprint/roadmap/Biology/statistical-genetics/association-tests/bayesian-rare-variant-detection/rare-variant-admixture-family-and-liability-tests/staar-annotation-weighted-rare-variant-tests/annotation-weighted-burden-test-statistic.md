# Annotation-weighted burden test statistic

This page concerns the burden test of the STAAR framework. That test weights each rare variant of a set both by its minor allele frequency and by its rank under one functional annotation. The page asks how the resulting statistic is distributed when the variant set has no effect on the trait.

For $n$ subjects with trait $Y_i$ (mean $\mu_i$), covariates $X_i$ and genotypes $G_i = (G_{i1}, \dots, G_{ip})$ of a set of $p$ rare variants, consider $g(\mu_i) = \alpha_0 + X_i^\top \alpha + G_i^\top \beta$. Here $g$ is the link function (the identity for a continuous trait, the logit for a dichotomous trait), $\alpha_0$ is an intercept, and $\alpha$ and $\beta = (\beta_1, \dots, \beta_p)$ are vectors of regression coefficients. For related samples the model has an additional random effect $b \sim N(0, \sum_l \theta_l \Phi_l)$ with variance components $\theta_l$ and known covariance matrices $\Phi_l$. The test of $H_0 : \beta = 0$ uses the marginal scores $S_j = \sum_i G_{ij}(Y_i - \hat\mu_i)$, where $\hat\mu_i$ is the estimated mean of $Y_i$ computed under the null model.

Model the effects as $\beta_j = c_j \gamma_j$ with latent causal indicator $c_j$ (equal to $1$ when variant $j$ is causal and $0$ otherwise), $\pi_j = \mathbb{E}[c_j]$ and $|\gamma_j| \propto w_j = \mathrm{Beta}(\mathrm{MAF}_j; a_1, a_2)$. The weight $w_j$ is the density of the Beta distribution with parameters $a_1, a_2$ evaluated at the minor allele frequency $\mathrm{MAF}_j$ of variant $j$. Common choices are $a_1 = 1, a_2 = 25$, which upweights rarer variants, and $a_1 = a_2 = 1$, which gives all variants equal weight. For annotations $k = 0, \dots, K$ with values $A_{jk}$ across all $M$ sequenced variants, estimate

$$\hat\pi_{jk} = \frac{\operatorname{rank}(A_{jk})}{M}, \qquad \hat\pi_{j0} = 1,$$

where $\operatorname{rank}(A_{jk})$ is the rank of $A_{jk}$ among the values of annotation $k$ over all $M$ variants. A binary annotation therefore gives $\hat\pi_{jk} \in \{0, 1\}$. The annotation-$k$ burden statistic is

$$Q_{\mathrm{Burden},k} = \Big(\sum_{j=1}^{p} \hat\pi_{jk} w_j S_j\Big)^2.$$

**Theorem.** Under $H_0$, $Q_{\mathrm{Burden},k}$ is asymptotically a scaled $\chi^2_1$, accounting for linkage disequilibrium among the variants.

## Depends on

- [Default SKAT variant weight from the Beta(1, 25) density](../../../skat-variance-component-test/beta-weight.md)

## Proof depends on

None.

## Expansion

Writing $\beta_j = (1 - \pi_j)\delta_0 + \pi_j \gamma_j$ makes each variant a point mass at zero with probability $1 - \pi_j$. The burden test assumes $\beta_j \propto \pi_j w_j$. Weighting by MAF alone upweights the many non-causal rare variants of a whole-genome variant set. Annotation ranks instead concentrate the weight on variants likely to be functional, for example annotation principal components summarizing epigenetic, conservation or protein-function scores, transformed to the PHRED scale. The intercept annotation $k = 0$ recovers the conventional MAF-weighted burden test.

## Sources

- X. Li, Z. Li, H. Zhou et al., "Dynamic incorporation of multiple in silico functional annotations empowers rare variant association analysis of large whole-genome sequencing studies at scale", Nature Genetics 52 (2020), <https://doi.org/10.1038/s41588-020-0676-4> (PMC7483769). Online Methods, sections "Conventional variant-set tests" and "STAAR incorporating multiple functional annotations".
