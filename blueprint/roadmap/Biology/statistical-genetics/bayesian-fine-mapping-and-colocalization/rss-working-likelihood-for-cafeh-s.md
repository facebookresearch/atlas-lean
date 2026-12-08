# RSS working likelihood for CAFEH-S

This page is about CAFEH-S, the version of CAFEH that is fit from summary statistics and an LD matrix instead of individual-level data. It sets out the likelihood for the effect vector of one trait that CAFEH-S uses in place of the likelihood of the individual-level trait values.

Let $X \in \mathbb{R}^{N \times G}$ hold the genotypes of $N$ individuals at $G$ variants in a locus. Fix a trait $t$, and let $b_t \in \mathbb{R}^G$ be the vector of effects of the $G$ variants on trait $t$ in the CAFEH multiple-regression model. Let $\hat\beta_t \in \mathbb{R}^G$ be the marginal effect estimates from simple linear regressions of trait $t$ on each variant separately, with $i$-th entry $\hat\beta_{ti}$, and let $\hat\sigma_t \in \mathbb{R}^G$ be their standard errors, with $i$-th entry $\hat\sigma_{ti}$. Let $\hat R$ be the $G \times G$ sample LD matrix computed on $X$ (in practice it may be estimated from a reference panel). For each variant $i = 1, \dots, G$, let $s_i = \sqrt{\hat\beta_{ti}^2/N + \hat\sigma_{ti}^2}$, so that $s_i^2 = \hat\beta_{ti}^2/N + \hat\sigma_{ti}^2$. Let $\hat S = \operatorname{diag}(s_1, \dots, s_G)$ be the $G \times G$ diagonal matrix whose $i$-th diagonal entry is $s_i$. $\mathcal{N}(\mu, \Sigma)$ is the multivariate normal distribution with mean $\mu$ and covariance $\Sigma$.

**Definition.** The **RSS likelihood** of $b_t$ used by CAFEH-S is the likelihood of the marginal estimates $\hat\beta_t$ under the RSS model
$$\hat\beta_t \sim \mathcal{N}\big(\hat S \hat R \hat S^{-1} b_t,\ \hat S \hat R \hat S\big).$$
CAFEH-S does inference on $b_t$ with this likelihood in place of the likelihood of the trait values of trait $t$ given $X$ and $b_t$.

## Depends on

- [CAFEH model and component colocalization](cafeh-model-and-component-colocalization.md)

## Proof depends on

None.

## Sources

- M. Arvanitis, K. Tayeb, B. J. Strober and A. Battle, "Redefining tissue specificity of genetic regulation of gene expression in the presence of allelic heterogeneity", The American Journal of Human Genetics 109 (2022), 223–239, Material and methods, section "Fitting CAFEH from summary statistics", <https://doi.org/10.1016/j.ajhg.2022.01.002> (PMC8874223).
- X. Zhu and M. Stephens, "Bayesian large-scale multiple regression with summary statistics from genome-wide association studies", Annals of Applied Statistics 11 (2017), 1561–1592, Proposition 2.1.
