# Is Scalar MRACSolution

A Carathéodory solution of the plant, reference model and adaptation law with the
specified initial values `x₀`, `xm₀` and `θhat₀`. For every `t` with `0 ≤ t`, the
trajectories `x`, `xm` and `θhat` are absolutely continuous on `[0, t]`, the three
right-hand sides `θ * x + u`, `-a_m * xm + r` and `γ * x * (x - xm)` are interval integrable
on `[0, t]`, and the integral equations `x t = x₀ + ∫ s in (0 : ℝ)..t, θ * x s + u s`,
`xm t = xm₀ + ∫ s in (0 : ℝ)..t, -a_m * xm s + r s` and
`θhat t = θhat₀ + ∫ s in (0 : ℝ)..t, γ * x s * (x s - xm s)` hold, where `u` is
`scalarMRACControl a_m r x θhat`. Regularity and integrability are local to nonnegative
times.
