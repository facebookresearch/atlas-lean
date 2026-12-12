# Predictor

Linear predictors at gene `g` and individual `j`, for genotypes `s` (SNP × individual) and known
covariates `f` (factor × individual): for `i = 0` the genetic term
`∑ n, 1[association n g] * effect n g * s (n, j)`, for `i = 1` the known-factor term
`∑ c, weight g c * f (c, j)`, and for `i = 2` the hidden-factor term `∑ k, loading g k * x k j`,
where `x` are the hidden-factor values.
