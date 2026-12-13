# The sparse group-lasso criterion is convex and attains its minimum

For a fixed gene with `M` cis-SNPs and `P` tissues, sample counts `N i > 0` and tuning
parameters `0 ≤ lam₁` and `0 ≤ lam₂`, the criterion
`∑ i, ‖Y i - X i B·i‖² / (2 * N i) + lam₁ * ∑ i, ‖B·i‖₁ / N i + lam₂ * ∑ j, ‖Bj·‖₂`
is convex in the effect matrix `B` and has a global minimizer. The minimizer is unique
whenever the least-squares part is strictly convex in `B`, and full column rank of every
tissue's design matrix, expressed by injectivity of its matrix action, makes that part
strictly convex.

The claims are deterministic: no model, noise distribution or independence assumption is
used, and existence holds for every such criterion, zero tuning parameters and
rank-deficient designs included. Each tissue has its own observed samples, so donor sets
may overlap or be incomplete. In the source, `X i` holds centered genotypes and `Y i`
covariate-adjusted expression under the model `Y i = X i B·i + ε i`.

## Sources

- Y. Hu, M. Li, Q. Lu, H. Weng et al., "A statistical framework for cross-tissue transcriptome-wide association analysis", Nature Genetics 51 (2019), 568–576, Online Methods, "Penalized regression model for cross-tissue expression imputation", https://doi.org/10.1038/s41588-019-0345-7, PMCID PMC6788740. The source defines the estimator as a minimizer of this criterion; it does not state the convexity, existence, uniqueness or rank claims.
