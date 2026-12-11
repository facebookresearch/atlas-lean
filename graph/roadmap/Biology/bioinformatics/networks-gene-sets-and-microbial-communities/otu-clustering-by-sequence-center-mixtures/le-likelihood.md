# Lower bound on the likelihood

Let `D` be a dissimilarity, `x : Fin N → X` observed
sequences with `|D(x i, x i')| ≤ M` for all `i`, `i'`, let `L` and `U` be real numbers with
`0 < L`, and let `θ = (π, σ², c)` be a parameter for `k` clusters with nonnegative weights summing
to `1` and variances in `[L, U]`. Then
`((2 π U)^(-1/2) exp (-M ^ 2 / (2 L))) ^ N ≤ likelihood D x θ`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
