# PC-Select keeps its power under stratification

This page asks whether population stratification changes the power to detect causal SNPs when a mixed model with a GRM built from selected SNPs is fitted with or without principal components as fixed effects.

**Setting.** In a genome-wide association study, a linear mixed model gives each candidate SNP a Wald statistic $\hat\beta^2/\operatorname{var}(\hat\beta)$, where $\hat\beta$ is the estimated effect of the SNP. The model first fits a random effect with covariance proportional to a genetic relationship matrix (GRM) built from a set of background SNPs. PC-Select ([PC-Select method](pc-select-method.md)) restricts the GRM to a cross-validated subset of the most associated background SNPs and includes the top $k$ principal components of the genotype matrix as fixed effects, with $k = 5$ in the simulations. The same subset-GRM model without the components is FaST-LMM Select.

**Simulation.** Each data set has 1000 individuals and 10,000 GRM SNPs. With stratification, the individuals are sampled from two populations with fixation index $F_{ST} = 0.05$, which measures how far allele frequencies differ between the populations, and the population means of the phenotype differ by $0.25$ standard deviations. Without stratification, the individuals come from a single population. A fraction of the GRM SNPs is causal, with Gaussian effect sizes. Power is measured by the mean Wald statistic over 50 separately simulated causal candidate SNPs with normally distributed effect sizes. Values are written as mean $\pm$ standard error over 100 simulations.

**Theorem.** In simulations with two populations at $F_{ST} = 0.05$ and a fraction $0.005$ of SNPs causal, the mean Wald statistic at causal SNPs was unchanged by stratification with the components ($16.3 \pm 0.1$ with and without) and reduced without them ($14.3 \pm 0.2$ versus $16.4 \pm 0.1$).

## Depends on

- [PC-Select method](pc-select-method.md)

## Proof depends on

None.

## Expansion

The components also denoise the selection step. Under stratification, the SNPs that PC-Select chooses are more often genuinely associated, so fewer are needed (about $20$ versus about $240$ in the reported simulations).

## Sources

- G. Tucker, A. L. Price and B. Berger, "Improving the power of GWAS and avoiding confounding from population stratification with PC-Select", Genetics 197 (2014), 1045–1049, Figure 1A and accompanying text, <https://doi.org/10.1534/genetics.114.164285>, PMCID PMC4096359.
