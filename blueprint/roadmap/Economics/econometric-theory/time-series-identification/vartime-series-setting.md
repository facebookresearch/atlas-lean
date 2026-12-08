# VARTime Series Setting

Time-series setting for local projections and recursive VARs: `w_t = (r_t, x_t, y_t, q_t)`
in `L^2`, its VAR(∞) coefficients `A`, inverse coefficients `C`, intercept `c`, innovation
covariance `covU` and Cholesky factor `cholB`, with the source's Assumption 1 (stationarity,
pure nondeterminism, nonsingular spectrum, summable Wold coefficients via `C`), the VAR(∞)
projection with `L^2` convergence and invertible lag polynomial, positive definite `covU`,
positive LP-innovation variance, and the Cholesky factorization.
