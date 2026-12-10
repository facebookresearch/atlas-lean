# Bulk Dissipation Density

The bulk dissipation density on side `s` at `(t, x)`: `η ‖∇u‖² + ∑ₖ (cₖ Dₖ / (k_B T)) ‖∇μₖ‖²`,
where `‖∇u‖²` is the squared Frobenius norm of the velocity gradient (`velocityGradientSq`),
`η = m.viscosity`, and `cₖ`, `Dₖ`, `k_B T` and `μₖ` are as in the solute flux.
