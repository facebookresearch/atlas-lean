# Mendelian randomization

The covariance of the group-wise eQTL latent model admits two successive Woodbury
inversions. Here `B` maps hidden groups to genes and `W` maps confounders to genes.

The positive residual noise scale `σ₂` is explicit to ensure that the covariance and the
matrices inverted below are nonsingular; no rank assumption on `B` or `W` is needed.
The expression inverts only an `m × m` matrix and an `h × h` matrix, replacing the direct
`n × n` covariance inversion when the numbers of groups and confounders are small.

## Sources

- W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using sparse graphical models", BMC Bioinformatics 16 (2015), 2, Theorem 1 and Eqs. (12)–(13), https://doi.org/10.1186/s12859-014-0421-z.
