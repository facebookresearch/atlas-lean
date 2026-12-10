# Law of the random effect

`N(0, σ² K)`, Mathlib's `multivariateGaussian 0 (σ² • K)`.
When `σ² K` is positive semidefinite (for example `σ² ≥ 0` and `K` a cluster relationship
matrix of a positive semidefinite `A`) it is the Gaussian law with covariance `σ² K`; otherwise
Mathlib's convention makes it the Dirac mass at `0`.

## Sources

- A. Akbari, A. Perry, A. R. Barton et al., "Ancient DNA reveals pervasive directional selection across West Eurasia", Nature 654 (2026), Methods, Eq. (1) (`g_j ~ MVN(0, σ_j² K)`).
