# ZINB-WaVE factor model for single-cell counts

The ZINB-WaVE model treats each entry of a cells-by-genes count matrix as a zero-inflated negative binomial variable whose log-mean and logit dropout probability are linear in known cell-level covariates, known gene-level covariates and a low-rank matrix of unobserved cell-level factors. The factors are estimated by penalized maximum likelihood, and the quadratic penalty on the factor matrices is equivalent to a nuclear-norm penalty on their product.

- [ZINB-WaVE regression model and penalized likelihood](zinb-wave-regression-model-and-penalized-likelihood.md)
- [Nuclear-norm form of the ZINB-WaVE factor penalty](nuclear-norm-form-of-the-zinb-wave-factor-penalty.md)
- [Single-cell genomics](single-cell-genomics/README.md)
- [Single-cell and bulk expression analysis](single-cell-and-bulk-expression-analysis/README.md)
- [Zero-inflated negative binomial graphical models](zero-inflated-negative-binomial-graphical-models/README.md)
- [Batch-effect identifiability in single-cell designs](batch-effect-identifiability-in-single-cell-designs/README.md)
- [Residual over-dispersion in single-cell expression](residual-over-dispersion-in-single-cell-expression/README.md)
- [Sequencing budget allocation in single-cell RNA-seq](sequencing-budget-allocation-in-single-cell-rna-seq/README.md)
