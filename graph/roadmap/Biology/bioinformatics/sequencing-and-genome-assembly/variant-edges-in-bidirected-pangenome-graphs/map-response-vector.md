# Map response Vector

Under `noiseLaw`, the group intercepts `u.1 ~ N(0, G)` and the residuals `u.2 ~ N(0, R)` are
independent, where `G = groupCov` and `R = errorCov` are diagonal with nonnegative variance
components (zero allowed). Then `responseVector u = Xβ + Z u.1 + u.2` has the full multivariate
law `N(Xβ, ZGZᵀ + R)`, where `X = fixedDesign`, `β = coefficients` and `Z = incidence`. This
specializes the Gaussian response theorem; the law is not inferred from the covariance alone.
