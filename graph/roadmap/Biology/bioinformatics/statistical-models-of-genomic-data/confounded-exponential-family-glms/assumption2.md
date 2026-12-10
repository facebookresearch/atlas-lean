# Sub-Gaussian covariates with a well-conditioned second moment (Assumption 2)

The rows `x_i`
of the design are `ν`-sub-Gaussian (`IsSubGaussianVector`) with second moment `Σ_x = E[x_i x_iᵀ]`
satisfying `C⁻¹ ≤ λ_d(Σ_x) ≤ λ_1(Σ_x) ≤ C`, where `λ_k` is the `k`-th largest eigenvalue
(`Matrix.sortedEigenvalue`). Independence and identical distribution of the rows are part of
`IsConfoundedSample`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 3, Assumption 2.
