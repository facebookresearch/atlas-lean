# Variance-ratio adjustment for a logistic mixed-model score

For binary phenotypes and
allele counts, the null logistic mixed model has `logit μᵢ = Xᵢ α + bᵢ`, with an intercept in
`X` and Gaussian random effects of covariance `τ Ψ`. PQL and AI-REML fitting provide the fixed
null-fit inputs below. The fitted weights, covariance, projection and adjusted genotype are
exactly the displayed `W`, `Σ`, `P` and `g` formulas.

Given the null score moments stated in the working model, the adjusted score has mean zero
and variance `r / rHat`. Consequently its variance differs from one by at most `ε` whenever
`|r / rHat - 1| ≤ ε`; this makes the page's approximation conditional on ratio-estimation
accuracy, rather than claiming an unconditional guarantee. SAIGE reuses a ratio estimated
from a small random pilot set of variants (30 in the cited paper); fitting and pilot estimation
are preprocessing, and are not asserted to produce this error bound.

The fitted inputs are held fixed when taking moments. Positivity and nonsingularity hypotheses
exclude degenerate working variances and unidentified covariates. With `p` fixed, evaluation
uses at most `(4 * (p + 1) + 9) * n` unit arithmetic operations per variant, after precomputing
`B`, residuals and weights; this is the post-fit `O(n)` claim.

## Sources

- W. Zhou et al., *Efficiently controlling for case-control imbalance and sample relatedness in large-scale genetic association studies*, Nature Genetics 50 (2018), 1335–1341, https://doi.org/10.1038/s41588-018-0184-y, Online Methods, “Generalized linear mixed model for binary traits” and “Estimate variance component and other model parameters (Step 1)”.
