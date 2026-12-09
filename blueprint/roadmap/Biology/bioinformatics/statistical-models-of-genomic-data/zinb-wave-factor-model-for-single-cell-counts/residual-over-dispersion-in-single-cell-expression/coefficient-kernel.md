# Prior of the trend coefficients given the variance

For a prior mean `m_β` and a prior
covariance matrix `V_β` of the `L` coefficients `β = (β_1, …, β_L)`, the kernel sends the trend
variance `σ²` to `β ∣ σ² ∼ N(m_β, σ² V_β)`, a multivariate Gaussian on `ℝ^L`. When `σ² V_β` is
not positive semidefinite (as for `σ² < 0` and `V_β ≠ 0`), `multivariateGaussian` is the point
mass at `m_β`.
