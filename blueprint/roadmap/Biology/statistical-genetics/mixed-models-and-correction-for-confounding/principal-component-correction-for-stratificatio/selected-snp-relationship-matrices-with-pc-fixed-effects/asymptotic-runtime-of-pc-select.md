# Asymptotic runtime of PC-Select

This page asks how the computational cost of PC-Select grows with the number of individuals and the number of genotyped markers, compared with the mixed model it extends.

**Setting.** PC-Select ([PC-Select method](pc-select-method.md)) fits a linear mixed model whose random effect has covariance proportional to a genetic relationship matrix (GRM) built from a cross-validated subset of the most associated background SNPs. It also includes the top $k$ principal components of the genotype matrix as fixed effects. The underlying mixed model is that subset-GRM model without the components, called FaST-LMM Select. The markers are the genotyped SNPs.

**Proposition.** The asymptotic cost of PC-Select is that of the underlying mixed model, quadratic in the number of individuals and linear in the number of markers.

## Depends on

- [PC-Select method](pc-select-method.md)
- [Variance components of the linear mixed model](../../bolt-lmm-mixed-model-association/model.md): the mixed model with a random effect of covariance proportional to the GRM

## Proof depends on

None.

## Sources

- G. Tucker, A. L. Price and B. Berger, "Improving the power of GWAS and avoiding confounding from population stratification with PC-Select", Genetics 197 (2014), 1045–1049, main text (paragraph on runtime), <https://doi.org/10.1534/genetics.114.164285>, PMCID PMC4096359.
