# Conditional Granger causality of differenced series, in the time domain

Fit the `X` equation of the joint VARs `(Δ^k X, Δ^k Z)` and
`(Δ^k X, Δ^k Y, Δ^k Z)` by population least squares using the same `p` past lags.
The other response equations are separable and do not affect these fits. The intercepts
account for means. Assume finite coordinate sets, square integrability of the differenced
series, and positive definite full-model error covariance `Σ₃`. These are the finite-order,
finite-variance, nonsingular conditions for the source's log-determinant formula.

Both population fits exist under these moment conditions. For any choices of fitted
coefficients, `F = log (det Σ₁ / det Σ₃)` is nonnegative: nesting gives positive semidefinite
`Σ₁ - Σ₃`. It is zero exactly when adding the past of `Y` leaves the optimal prediction
of every `X` coordinate unchanged almost surely. In particular, it is zero if all
past-`Y` coefficients in the full `X` equation vanish. This is the source's entirely
`Z`-mediated case, interpreted as a sufficient linear-prediction condition. No uniqueness
of coefficients is required. For a single `X` coordinate the formula is the logarithm
of the ratio of residual variances.

The statement applies at each time, hence also to stationary `k`-th differences of
ARIMA series; the nested-projection property requires only the stated moment conditions.

## Sources

- C. Zou, C. Ladroue, S. Guo and J. Feng, "Identifying interactions in the time and frequency domains in local and global networks - A Granger Causality Approach", BMC Bioinformatics 11, 337 (2010), Methods, conditional Granger causality in the time domain, Eqs. (1)-(6), https://doi.org/10.1186/1471-2105-11-337.
