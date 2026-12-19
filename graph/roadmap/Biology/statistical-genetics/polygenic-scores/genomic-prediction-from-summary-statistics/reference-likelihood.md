# Reference Likelihood

The summary-statistic likelihood with a supplied diagonal `d` and LD matrix `B`: given
`θ = (β, σ²β, σ²ε)`, the multivariate Gaussian law `N(D⁻¹ᐟ² B D¹ᐟ² β, σ²ε D⁻¹ᐟ² B D⁻¹ᐟ²)`
with `D¹ᐟ² = halfDiag d` and `D⁻¹ᐟ² = invHalfDiag d`. A negative `σ²ε` is read as `0`, and for
a covariance that is not positive semidefinite `multivariateGaussian` is the point mass at the
mean.
