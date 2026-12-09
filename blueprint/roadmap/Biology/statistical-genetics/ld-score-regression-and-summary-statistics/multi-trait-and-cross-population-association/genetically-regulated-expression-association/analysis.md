# Analysis

Data and conditions for a reference-trained, gene-indexed PrediXcan analysis: for each
gene, elastic-net fits with α = 1/2 for every candidate penalty on every training fold (the
folds hold individuals out), the penalty minimising the held-out mean squared error, the
full-sample elastic-net fit at that penalty, LASSO fits (α = 1) for every penalty,
single-marker least-squares fits with intercept and their marginal scores, the imputed GReX of
each GWAS individual, and one association test per gene with null `{0}`.

It also requires two population facts. The accuracy ceiling: for a probability measure,
measurable genotypes `x`, square-integrable noise `ε` independent of `x`, expression equal to
`grex M w x + ε` almost surely and of positive variance, the squared correlation `corrSq` of
the expression with any square-integrable function of the genotypes is at most
`Var(grex M w x) / Var(expression)`. The mixed-model covariance: for a standardized genotype
matrix `Z`, nonnegative `σ_local²` and `σ_e²`, square-integrable genetic and noise effects
that are independent, with genetic covariance `GRM(Z) σ_local²` and uncorrelated noise of
variance `σ_e²`, the response `C b + genetic + noise` has covariance
`GRM(Z) σ_local² + I σ_e²`.
