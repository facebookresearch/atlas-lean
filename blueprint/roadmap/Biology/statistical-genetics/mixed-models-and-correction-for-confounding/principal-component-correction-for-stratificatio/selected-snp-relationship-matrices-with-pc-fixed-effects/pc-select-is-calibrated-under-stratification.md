# PC-Select is calibrated under stratification

This page asks whether association statistics from a mixed model with a GRM built from selected SNPs stay calibrated at null SNPs when the sample mixes two populations. It compares PC-Select with the same model fitted without principal components.

**Setting.** In a genome-wide association study, a linear mixed model gives each candidate SNP a Wald statistic after fitting a random effect with covariance proportional to a genetic relationship matrix (GRM) built from a set of background SNPs. When the GRM is restricted to the SNPs most associated with the phenotype, it no longer captures population structure. PC-Select ([PC-Select method](pc-select-method.md)) adds the top $k$ principal components of the genotype matrix to such a model as fixed effects, with $k = 5$ in the simulations. The same subset-GRM model without the components is FaST-LMM Select.

**Simulation.** Each data set has 1000 individuals and 10,000 GRM SNPs. The individuals are sampled from two populations with fixation index $F_{ST} = 0.05$, which measures how far allele frequencies differ between the populations. Ancestral minor allele frequencies are uniform on $[0.1, 0.5]$, and the population means of the phenotype differ by $0.25$ standard deviations. A fraction of the GRM SNPs is causal, with Gaussian effect sizes. Separately simulated candidate SNPs include 500 null SNPs that are not causal. The genomic-control inflation factor $\lambda_{GC}$ is the median Wald statistic over these null SNPs divided by the theoretical median under the null distribution. Values are written as mean $\pm$ standard error over 100 simulations.

**Theorem.** PC-Select statistics are calibrated in the presence of stratification, whereas the same subset-GRM model without the components is not: in simulations with two populations at $F_{ST} = 0.05$ and a fraction $0.005$ of SNPs causal, the genomic-control inflation factor was $1.01 \pm 0.01$ with the components and $1.26 \pm 0.03$ without.

## Depends on

- [PC-Select method](pc-select-method.md)
- [Genomic control inflation factor](../../../association-tests/two-stage-genome-wide-association-designs/genome-wide-scans-meta-analysis-and-multiple-testing/genome-wide-association-meta-analysis/genomic-control-inflation-factor.md): the genomic-control inflation factor reported

## Proof depends on

None.

## Expansion

Ancestry enters the phenotype through a few axes of variation, which the leading principal components span. A GRM built from a small set of associated SNPs does not span them, because association ranking selects for phenotypic correlation and not for differentiation. Including the components as fixed effects removes the ancestry signal from both the phenotype and the genotypes. Fixed-effect components do not account for family or cryptic relatedness, so the subset GRM itself must carry that signal.

## Sources

- G. Tucker, A. L. Price and B. Berger, "Improving the power of GWAS and avoiding confounding from population stratification with PC-Select", Genetics 197 (2014), 1045–1049, Table 1 and accompanying text, <https://doi.org/10.1534/genetics.114.164285>, PMCID PMC4096359.
