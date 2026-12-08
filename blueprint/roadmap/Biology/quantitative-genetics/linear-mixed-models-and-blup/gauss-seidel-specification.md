# Convergence and variance updates of Gauss–Seidel sweeps for SNP-BLUP

For fixed positive marker and error variances, each residual-maintaining coordinate update
exactly minimizes the ridge objective in that coordinate. The objective is strictly convex;
complete sweeps in arbitrary permutations converge to its unique minimizer, characterized by
Henderson's equations with `G = σβ² I` and `R = σe² I`. In the independent Gaussian model
`y = 1 μ + Z β + e`, this is the plug-in BLUP: the known-fixed-effect conditional expectation
is already given by `MathlibExt.Biology.StatisticalGenetics.MixedModel.condExp_mixedModel`.

Between sweeps the pseudo-expectation variance estimates use absorbed fixed effects, with
the stated centered-data specialization when the only fixed effect is an intercept.
The multivariate refinement is the general mixed-model marker block, with one effect per
environment and positive definite error and marker-effect covariances. Its residual update
and exact coordinate minimum are specified for the resulting `K × K` system.

A nonempty sample is needed for intercept identifiability. The estimator clauses separately
require `n > 1`, invertible `Xᵀ X`, and a positive trace denominator. Convergence here keeps
the variance components fixed; the source gives no convergence guarantee for their outer
re-estimation loop or quantitative error bound for its REML approximation.

## Sources

- A. Xavier, D. E. Runcie and D. Habier, "Megavariate methods capture complex genotype-by-environment interactions", Genetics (2024), Efficient solvers, equations (31)–(41), https://doi.org/10.1093/genetics/iyae179.
