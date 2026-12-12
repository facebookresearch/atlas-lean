# Gsmr Off Diag

The off-diagonal entry of the GSMR covariance matrix for SNPs `i`, `j`: writing
`q k = bY k / bX k`, it is `r i j * √(vY i * vY j) / (bX i * bX j) +
q i * q j * (r i j * √(vX i * vX j) / (bX i * bX j) - vX i * vX j / (bX i ^ 2 * bX j ^ 2))`,
where `r i j` is the reference-panel LD correlation, `bX`, `bY` the marginal effects on the exposure
and the outcome and `vX`, `vY` their sampling variances, with `x / 0 = 0` and `√t = 0` for `t < 0`.
This is the `ij`-th element of `V` in Zhu et al. (2018), Methods ("The GSMR method"), which the
source writes for nonzero effects.
