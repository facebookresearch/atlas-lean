# Ld Residual GRM

The LD-residual GRM `(totalResidualVariance X P)⁻¹ • (R * Rᵀ)`, where
`R = ldResidualMatrix X P`: the cross-product matrix of the LD residuals divided by the sum of their
empirical variances. It is interpreted when `totalResidualVariance X P > 0`; when that sum is `0`
the inverse is `0` and so is the matrix.
