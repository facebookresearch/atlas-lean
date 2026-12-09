# SBayesR summary-statistic likelihood and BayesR hierarchy

For centered genotype
columns with positive squared lengths, the marginal estimates transform the working
regression `y = Xβ + ε`, `ε ~ N(0, σ²ε I)`, into a Gaussian law, for `σ²ε > 0`, with mean
`D⁻¹ᐟ² B D¹ᐟ² β` and covariance `σ²ε D⁻¹ᐟ² B D⁻¹ᐟ²`, including singular LD matrices.
The observed centered phenotype supplies the marginal estimates used in the reference
reconstruction `d̂_j = 1/(se_j² + b_j²/n_j)`. The reconstruction is a modeling approximation,
not an exact identity for arbitrary standard errors. The standardized-genotype rule
`d̂_j = n_j` is a separate reference construction.

The hierarchy hypotheses specify scaled inverse-chi-square variance marginals and,
conditional on the effect variance and fixed mixture weights `π c ≥ 0` summing to `1` with
variance multipliers `γ c ≥ 0`, independent BayesR marker effects. The first component is a
point mass at zero; the default grid is `(0, 0.01, 0.1, 1)`. The reference LD matrix `B̂` is
positive semidefinite with unit diagonal. For the exact and both reference likelihoods, for
almost every `b` under the prior predictive, the joint posterior is normalized likelihood times
prior, its effect marginal is the target `p(β | b, D, B)`, and full-conditional Gibbs updates of
markers and both variances preserve that target and retain the other coordinates.
This asserts the Gibbs target and update rule, without a convergence or mixing-rate claim.
At each state the genetic variance is the sample variance of `Xβ`, with divisor `n - 1`,
and SNP heritability is its share of genetic plus residual variance.

Positive real degrees of freedom and scales specify proper variance priors. The diagonal
reconstruction has positive denominators and marker sample sizes, as required for its
inverses. Centering is imposed on the observed phenotype, not on every realization of the
working Gaussian sampling model. The existing `ldMatrix X = XᵀX/n` is normalized explicitly;
it equals the correlation matrix directly for standardized columns.

## Sources

- L. R. Lloyd-Jones, J. Zeng, J. Sidorenko et al., "Improved polygenic prediction by Bayesian multiple regression on summary statistics", Nature Communications (2019), Methods, "SBayesR model overview", Equations 1–10, and "Reference LD matrix construction", https://doi.org/10.1038/s41467-019-12653-0.
