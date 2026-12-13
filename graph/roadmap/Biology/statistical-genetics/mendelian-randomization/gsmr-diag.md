# Gsmr Diag

The diagonal entry of the GSMR covariance matrix for SNP `i`:
`(bY i / bX i) ^ 2 * (vX i / bX i ^ 2 + vY i / bY i ^ 2 - vX i ^ 2 / bX i ^ 4)`, where `bX`, `bY`
are the marginal effects on the exposure and the outcome and `vX`, `vY` their sampling variances,
with `x / 0 = 0`. This is the `i`-th diagonal element of `V` in Zhu et al. (2018), Methods ("The
GSMR method"), which the source writes for nonzero effects.
