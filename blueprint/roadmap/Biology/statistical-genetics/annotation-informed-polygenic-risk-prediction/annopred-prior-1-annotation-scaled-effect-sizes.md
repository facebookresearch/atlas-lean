# AnnoPred prior 1: annotation-scaled effect sizes

This page defines the first empirical prior of AnnoPred, used to predict polygenic risk from GWAS summary statistics. It is a spike-and-slab prior on SNP effect sizes in which every SNP has the same chance of being causal, while the variance of a causal effect depends on the functional annotations that contain the SNP.

**Setting.** With standardized phenotype and genotypes and $Y = X\beta + \varepsilon$, where $Y$ is the phenotype vector of $N$ individuals, $X$ the genotype matrix of $M_0$ SNPs, $\beta$ the vector of SNP effects $\beta_i$ (random, independent across SNPs) and $\varepsilon$ the noise, with $X$, $\beta$ and $\varepsilon$ mutually independent, let $S_0, S_1, \dots, S_K$ be functional annotation categories ($S_0$ the whole genome) and suppose, as in stratified LD-score regression, that per-SNP heritability is additive over overlapping annotations: $\mathrm{Var}(\beta_i) = \sum_{j : i \in S_j} \tau_j$, with $\hat\tau_j$ estimated from GWAS summary statistics. Let $p_0 \in (0,1]$ be the overall proportion of causal SNPs (a tuning parameter) and $\hat H^2$ a summary-statistic estimate of chip heritability (an approximation to the Haseman–Elston estimator computed from the mean of $N\hat\beta_i^2$ and the mean LD score). Here $\hat\beta_i = X_i^{\mathsf T} Y / N$ is the marginal effect estimate of SNP $i$ and $X_i$ is the $i$-th column of $X$. Write $\mathcal{N}(0, v)$ for the normal distribution with mean $0$ and variance $v$, and $\delta_0$ for the point mass at zero.

**Definition.** *Annotation-scaled effect sizes, common causal proportion.* Each SNP effect has the spike-and-slab prior $\beta_i \sim p_0\, \mathcal{N}\!\Big(0, \frac{\hat\sigma_i^2}{p_0}\Big) + (1 - p_0)\,\delta_0, \qquad \hat\sigma_i^2 = c \sum_{j : i \in S_j} \hat\tau_j,$ with $c > 0$ chosen so that $\sum_i \hat\sigma_i^2 = \hat H^2$, where the sum runs over the $M_0$ SNPs. The estimates $\hat\tau_j$ can be negative, so this prior is defined only when $\sum_i \sum_{j : i \in S_j} \hat\tau_j > 0$ and $\hat\sigma_i^2 \ge 0$ for every $i$. Under this prior the prior variance of $\beta_i$ is $\hat\sigma_i^2$, so the total prior variance equals $\hat H^2$. Rescaling by $c$ adapts per-SNP heritabilities estimated with all reference SNPs to the much smaller set of SNPs used for prediction. The prior reduces to the point-normal prior of LDpred when all $\hat\tau_j$, $j \ge 1$, vanish.

## Depends on

- [Random-effects model of stratified LD-score regression](../ld-score-regression-and-summary-statistics/stratified-ld-score-regression/model.md)

## Proof depends on

None.

## Expansion

Under this prior, $\mathrm{Var}(\beta_i) = p_0 \cdot \hat\sigma_i^2/p_0 = \hat\sigma_i^2$, and summing gives $\hat H^2$ by the choice of $c$. When no annotation is informative, $\hat\sigma_i^2$ is constant, which recovers a single spike-and-slab. The prior is combined with the block-conditional likelihood of the marginal effects, and posterior means are computed by Gibbs sampling within LD blocks. $p_0$ and the choice of prior are tuned on held-out data. Annotations that concentrate heritability (conserved or tissue-specific functional regions) increase prediction accuracy across several complex diseases relative to annotation-agnostic priors.

## Sources

- Hu Y, Lu Q, Powles R, Yao X, Yang C, Fang F, Xu X, Zhao H, "Leveraging functional annotations in genetic risk prediction for human complex diseases" (2017), Methods, "Empirical prior of effect size" (first prior), <https://doi.org/10.1371/journal.pcbi.1005589>, PMCID PMC5481142.
