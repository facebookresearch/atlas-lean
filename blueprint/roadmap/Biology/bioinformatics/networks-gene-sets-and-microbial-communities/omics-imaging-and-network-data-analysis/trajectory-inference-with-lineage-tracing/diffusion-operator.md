# Diffusion Operator

Backward diffusion operator at time `t` for drift `-∇Ψ t` and noise coefficient `sqrt τ`:
`θ ↦ -⟪∇Ψ t, ∇θ⟫ + (τ / 2) Δθ`, with Mathlib's `gradient` and `Laplacian.laplacian`.
