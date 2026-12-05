# Hyperprior of the trend

For inverse-gamma shape `a`, scale `b`, prior mean `m_β` and
prior covariance `V_β`, the joint prior of `(σ², β)` is `σ² ∼ Inv-Gamma(a, b)` and
`β ∣ σ² ∼ N(m_β, σ² V_β)`. It is a probability law for `a, b > 0`.
