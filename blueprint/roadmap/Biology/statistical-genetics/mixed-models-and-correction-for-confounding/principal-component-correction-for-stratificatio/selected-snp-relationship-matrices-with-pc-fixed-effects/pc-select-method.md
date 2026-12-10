# PC-Select method

This page defines PC-Select, a linear mixed model for genome-wide association. PC-Select combines a genetic relationship matrix built from selected SNPs with principal components of the genotypes, and it computes association statistics when cases and controls may differ in ancestry.

**Setting.** In a genome-wide association study, a linear mixed model gives each candidate SNP a Wald statistic after fitting a random effect with covariance proportional to a genetic relationship matrix (GRM) built from a set of background SNPs. Restricting the GRM to the SNPs most associated with the phenotype raises power when few SNPs are causal, because the random effect then models the actual genetic architecture rather than an infinitesimal one. The restricted GRM, however, no longer captures population structure.

**Notation.** For $n$ individuals, the phenotype $y \in \mathbb{R}^n$, the covariates $X$ and the genotype matrix $W$ (individuals by SNPs) are mean centered. Each genotype column is divided by $\sqrt{2\hat p(1-\hat p)}$, where $\hat p$ is the estimated minor allele frequency. For a candidate SNP with genotype vector $w$, the mixed model is

$$
y = w\beta + X\alpha + u + \varepsilon,\qquad u \sim N(0, \sigma_g^2 K),\quad \varepsilon \sim N(0, \sigma_e^2 I).
$$

Here $\beta$ is the coefficient of the candidate SNP, $\alpha$ is the vector of covariate weights, $K$ is the GRM, $\sigma_g^2$ and $\sigma_e^2$ are the genetic and residual variance components, and $I$ is the $n \times n$ identity. Let $V = \sigma_g^2 K + \sigma_e^2 I$ and $Q = [w; X]$. Then $\hat\beta$ is the first entry of $(Q^\top V^{-1} Q)^{-1} Q^\top V^{-1} y$, $\operatorname{var}(\hat\beta)$ is the $(1,1)$ entry of $(Q^\top V^{-1} Q)^{-1}$, and the Wald statistic is $\hat\beta^2/\operatorname{var}(\hat\beta)$. The top $k$ principal components of the genotype matrix are the $k$ leading eigenvectors of $WW^\top$, formed from all of the genotype data. The background SNPs are ranked by their linear-regression Wald statistic, which is the same statistic with $\sigma_g^2$ fixed to $0$. Ten-fold cross-validation on predictive log-likelihood chooses how many top-ranked SNPs form the GRM.

**Definition.** PC-Select fits the mixed model with the top $k$ principal components of the genotype matrix included as fixed effects (a fixed $k = 5$ in the reported analyses, or $k$ chosen by cross-validation or Tracy–Widom statistics), the GRM being built from a cross-validated subset of the most associated background SNPs. The variance components are estimated by restricted maximum likelihood.

## Depends on

- [Span of the top axes of variation](../top-axes-span.md): the top $k$ principal components used as fixed effects
- [Genetic relationship matrix](../../../greml-and-haseman-elston-estimation-of-snp-herit/grm.md): the GRM built from the selected background SNPs
- [Variance components of the linear mixed model](../../bolt-lmm-mixed-model-association/model.md): the mixed model with a random effect of covariance proportional to the GRM
- [REML projection matrix](../../../greml-and-haseman-elston-estimation-of-snp-herit/reml-proj.md): restricted maximum likelihood on error contrasts orthogonal to the fixed effects

## Proof depends on

None.

## Remarks

The source's simulation findings for PC-Select, beyond the definition above.

- "We found that when few SNPs were causal ($P$ = 0.005), FaST-LMM Select inflated null statistics in the presence of population stratification ($\lambda_{GC}$ = 1.26 ± 0.03), whereas PC-Select was properly calibrated ($\lambda_{GC}$ = 1.01 ± 0.01) (Table 1)." (main text, simulation results)
- "Moreover, FaST-LMM Select lost power in the presence of population stratification (measured by the mean Wald statistic on causal SNPs: 14.3 ± 0.2 with stratification *vs.* 16.4 ± 0.1 without), whereas PC-Select’s power in simulations with and without population stratification was not significantly different (16.3 ± 0.1 *vs.* 16.3 ± 0.1) (Figure 1)." (main text, simulation results)

## Sources

- G. Tucker, A. L. Price and B. Berger, "Improving the power of GWAS and avoiding confounding from population stratification with PC-Select", Genetics 197 (2014), 1045–1049, main text (paragraph introducing PC-Select, and the simulation results with Table 1 and Figure 1) and Materials and Methods, "Statistical methods", PC-Select Steps 1–4, <https://doi.org/10.1534/genetics.114.164285>, PMCID PMC4096359.
