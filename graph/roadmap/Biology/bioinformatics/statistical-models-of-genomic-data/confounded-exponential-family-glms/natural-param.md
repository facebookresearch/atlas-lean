# Natural parameters of the confounded exponential-family GLM

For `p` genes, `d` observed
covariates and `r` unmeasured confounders, the natural parameters of the expression vector are
`θ = B x + Γ z ∈ ℝ^p`, with direct effects `B ∈ ℝ^(p×d)` of the covariates `x ∈ ℝ^d` and loadings
`Γ ∈ ℝ^(p×r)` of the confounders `z ∈ ℝ^r`. Given `θ`, the expression of gene `j` follows a regular
one-parameter exponential family with natural parameter `θ_j`
(`MathlibExt.Probability.RegularExpFamily`), independently across genes.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.1.
