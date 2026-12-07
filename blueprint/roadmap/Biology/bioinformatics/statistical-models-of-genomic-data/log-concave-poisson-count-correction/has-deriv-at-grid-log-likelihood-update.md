# The partial derivative

**The partial derivative** of the quadrature log-likelihood in `φ q`, as in the source:
`∂ℓ / ∂φ_q` is
`∑ₓ n_x w_{xq} e^{φ_q} / ∑_{q'} w_{xq'} e^{φ_{q'}} - (∑ₓ n_x) e^{φ_q} / ∑_{q'} e^{φ_{q'}}`
(`hasFDerivAt_gridLogLikelihood` gives the full derivative).
