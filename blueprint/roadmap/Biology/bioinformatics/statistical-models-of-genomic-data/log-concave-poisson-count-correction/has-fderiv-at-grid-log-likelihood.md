# The gradient of the quadrature log-likelihood

Its partial derivative in `φ q` is the
posterior occupancy of the grid index `q`, the expected number of bases whose latent index is `q`
given their counts under the quadrature model, minus the occupancy the prior alone predicts:
`∑ₓ n_x w_{xq} e^{φ_q} / ∑_{q'} w_{xq'} e^{φ_{q'}} - (∑ₓ n_x) e^{φ_q} / ∑_{q'} e^{φ_{q'}}`.
With distinct grid points this is the occupancy of the log-rate `η q`; otherwise the occupancy of
a log-rate sums over the indices that give it.
