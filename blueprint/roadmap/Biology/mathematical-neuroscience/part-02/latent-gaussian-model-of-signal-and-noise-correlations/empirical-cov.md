# Empirical Cov

Empirical covariance `cov(u, v) = (1/T) ∑_t (u_t - ū) (v_t - v̄)ᵀ` over `T` frames, as
a `d × e` matrix. For `T = 0` every entry is the junk value `0`; the page uses `T ≥ 1`.
Unlike the unbiased sample covariance (divisor `T - 1`), this uses the page's `1/T`.
