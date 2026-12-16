# Generalized Estimating Equations

Generalized estimating equations for independent clusters with unequal cluster sizes,
known inverse link `h` and variance function `v`, and only specified marginal means and
variances. The wanted data are the estimating function and its set of solutions, allowing
an empty solution set. Working correlation and scale estimates are functions of the complete
array of Pearson residuals. The estimating function is `GEE.geeEstFun` of the clusters' mean maps
and plug-in working covariances, with Jacobians `GEE.meanJacobian`.
Working independence yields the ordinary GLM independence quasi-score, and singleton clusters
yield the scalar quasi-likelihood equation regardless of the working correlation parameter.

The equations are specified on the admissible parameter domain: marginal means are
differentiable, variance factors and estimated scale are positive, and working correlations
are positive definite. Admissibility records the regularity and nonsingularity needed
to interpret the displayed derivative and inverse covariance. Square-integrability makes
the two marginal moments finite; no joint response distribution is specified.

## Sources

- K.-Y. Liang and S. L. Zeger, "Longitudinal data analysis using generalized linear models", Biometrika 73 (1986), 13–22, https://doi.org/10.1093/biomet/73.1.13.
