# Controlled Trajectory

Integral formulation of the controlled normalized SIR equations: `x` and `y` are
continuous on `[0, T]`, `-γ σ x y` and `γ σ x y - γ y` are integrable on `[0, T]`, and for
`t ∈ [0, T]`, `x(t) = x₀ - ∫₀ᵗ γ σ x y` and `y(t) = y₀ + ∫₀ᵗ (γ σ x y - γ y)`. Integrable
right-hand sides allow switching controls and determine absolutely continuous state
trajectories.
