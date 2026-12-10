# Gaussian Pair

Let `x₀ = x`, `x₁ = y`, and `S i j = K xᵢ xⱼ` be the two-point matrix.
When `S` is positive semidefinite, `gaussianPair K x y` is the centered Gaussian law with
covariance `S`; singular matrices are allowed. If `S` is not positive semidefinite,
Mathlib's `multivariateGaussian 0 S` is the point mass at zero.
