# Quadrature mixed Poisson mass identity

For every grid, `P^Q_φ` is the mixed Poisson mass
function over the measure `∑_q (e^{φ_q} / ∑_{q'} e^{φ_{q'}}) δ_{e^{η_q}}`, to which each
index `q` contributes the point mass `e^{φ_q} / ∑_{q'} e^{φ_{q'}}` at the rate `e^{η_q}` (indices
with the same rate add up). On a nonempty grid this measure is a probability measure, the latent
law of `marginal_eq_poissonMixtureReal` with the integrals over `ℝ` replaced by sums over the
grid; on the empty grid it is `0`, and both sides are `0`.
