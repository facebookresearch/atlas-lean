# Logistic mixed-model score test with multiple variance components

The derivative at `β = 0` of the log mass of the observed binary phenotype vector under
`conditionalPhenotypeLaw X fit.1 G β (WithLp.toLp 2 fit.2.1)` is `Gᵀ(y - π̂₀)`.
This product Bernoulli law expresses the logistic model and conditional independence.
The random-effect law `multivariateGaussian 0 (AverageInformation.covarianceAt V fit.2.2)`
is used in the working response law. A converged PQL run using AI-REML yields the shared
null fit. The score is `Gᵀ(y - π̂₀)`, and its
estimated null variance is `GᵀP̂G`. The normalized squared score is referred to chi-square one;
the distributional equality below concerns the frozen Gaussian working model.

The hypotheses require a nonempty sample, at least one variance component (`K > 0`), covariates
including an intercept, nonnegative
variance components, positive-semidefinite relatedness matrices, nonsingular
GLS matrices, nonsingular average information along the run and at its limit, and convergence
of the stated full-step iteration while retaining nonnegative variance components. This is an
admissible full-step AI-REML instance; no universal convergence or exact finite-sample
chi-square law for binary outcomes is asserted.
A positive denominator restricts testing to identifiable variants. The same fitted `P̂`
and residual vector serve every variant. The quadratic-form expansion records the computation
underlying the source's `O(n²)` per-variant cost remark; operation counts are not formalized.

## Sources

- H. Chen, C. Wang, M. P. Conomos et al., *Control for population structure and relatedness for binary traits in genetic association studies via logistic mixed models*, The American Journal of Human Genetics 98 (2016), 653–666, https://doi.org/10.1016/j.ajhg.2016.02.012, Material and Methods, “Logistic Mixed Models and Score Tests”, Equation 1 and score-test formulas, and Appendix A.
