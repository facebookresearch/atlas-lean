# Annotation-dependent causal proportion prior

This page defines the second empirical effect-size prior of AnnoPred. It is a spike-and-slab prior on SNP effects for polygenic risk prediction from GWAS summary statistics. In this prior, all causal SNPs share one effect-size variance, and functional annotations enter through the proportion of causal SNPs.

**Setting.** Let the phenotype $Y$ ($N \times 1$) and the genotypes $X$ ($N \times M_0$) of $N$ individuals at $M_0$ SNPs be standardized to mean zero and variance one, and let $Y = X\beta + \varepsilon$. Here $X$, $\beta$ and $\varepsilon$ are mutually independent, and the effects $\beta_i$ are independent random effects. Let $S_0, S_1, \dots, S_K$ be functional annotation categories ($S_0$ the whole genome), and write $S_k^c$ for the complement of $S_k$. Suppose, as in stratified LD-score regression, that per-SNP heritability is additive over overlapping annotations: $\mathrm{Var}(\beta_i) = \sum_{j : i \in S_j} \tau_j$. Here $\tau_j$ is the contribution of category $S_j$ to per-SNP heritability, and $\hat\tau_j$ is its estimate from GWAS summary statistics. Let $p_0 \in (0,1]$ be the overall proportion of causal SNPs (a tuning parameter). Let $\hat H^2$ be a summary-statistic estimate of chip heritability. It is an approximation to the Haseman–Elston estimator, computed from the mean of $N\hat\beta_i^2$ and the mean LD score. Here $\hat\beta_i = X_i^\top Y / N$ is the marginal effect estimate of SNP $i$, and $X_i$ is its genotype column. Let $H_0^2$ be the total heritability, estimated by $\hat H^2$. Write $\mathcal{N}(0, s^2)$ for the normal distribution with mean zero and variance $s^2$, and $\delta_0$ for the point mass at zero.

**Definition.** *Common effect size, annotation-dependent causal proportion.* Let $T_i = \big(\bigcap_{j : i \in S_j} S_j\big) \cap \big(\bigcap_{k : i \notin S_k} S_k^c\big)$ be the set of SNPs with exactly the same annotation membership as SNP $i$, and let $M_{T_i} = |T_i|$. Let $H_{T_i}^2$ be the heritability of the SNPs in $T_i$, and let $p_{T_i}$ be the proportion of causal SNPs in $T_i$. With $M_0$ SNPs in total and causal-effect variance $V$, so that $H_0^2 = p_0 M_0 V$,
$$\beta_i \sim p_{T_i}\, \mathcal{N}(0, V) + (1 - p_{T_i})\,\delta_0, \qquad V = \frac{H_0^2}{p_0 M_0}, \qquad p_{T_i} = \frac{p_0\, M_0\, H_{T_i}^2}{M_{T_i}\, H_0^2},$$
where the heritability of $T_i$ is estimated by apportioning $\hat H^2$ in proportion to the per-SNP estimates,
$$\hat H_{T_i}^2 = \frac{\sum_{k \in T_i} \sum_{j : k \in S_j} \hat\tau_j}{\sum_{k=1}^{M_0} \sum_{j : k \in S_j} \hat\tau_j}\, \hat H^2 .$$
This prior is defined only when $0 \le p_{T_i} \le 1$ for every $i$, that is, $0 \le H_{T_i}^2 \le M_{T_i} H_0^2 / (p_0 M_0)$. Under this prior the expected heritability of $T_i$ is $p_{T_i} M_{T_i} V = H_{T_i}^2$. The prior reduces to the point-normal prior of LDpred when all $\hat\tau_j$, $j \ge 1$, vanish.

## Depends on

- [Random-effects model of stratified LD-score regression](../ld-score-regression-and-summary-statistics/stratified-ld-score-regression/model.md)

## Proof depends on

None.

## Expansion

Under this prior, $\mathbb{E}[\#\text{causal in } T_i] = p_{T_i}M_{T_i}$, and each causal SNP contributes $V$. So the expected heritability of $T_i$ is $p_{T_i}M_{T_i}V = p_0 M_0 V\, H_{T_i}^2/H_0^2 = H_{T_i}^2$. When no annotation is informative, $p_{T_i} = p_0$, and this recovers a single spike-and-slab. The prior is combined with the block-conditional likelihood of the marginal effects, and posterior means are computed by Gibbs sampling within LD blocks. The value of $p_0$ and the choice of prior are tuned on held-out data.

## Sources

- Hu Y, Lu Q, Powles R, Yao X, Yang C, Fang F, Xu X, Zhao H, "Leveraging functional annotations in genetic risk prediction for human complex diseases" (2017), Methods, "Empirical prior of effect size" (second prior), <https://doi.org/10.1371/journal.pcbi.1005589>, PMCID PMC5481142.
