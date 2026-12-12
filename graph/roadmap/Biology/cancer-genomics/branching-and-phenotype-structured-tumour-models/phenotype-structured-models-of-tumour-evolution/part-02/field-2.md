# Sensitive–resistant Darwinian dynamics

**Sensitive–resistant Darwinian dynamics** (Satouri, Rezaei and Staňková 2025, system (4)).
The vector field on states `x = (x_S, x_R, u_R)` (`x 0`, `x 1`, `x 2`) of the system

`ẋ_S = x_S (r_max (1 - (α_SS x_S + α_SR x_R) / K) - d - m / k)`,
`ẋ_R = x_R G(u_R, x)`,   `u̇_R = σ ∂_v G(v, x)|_{v = u_R}`,

where `G` is `fitness` and sensitive cells have the strategy `u_S = 0`. The field is evaluated
at all real parameters and states. Outside the model's range (`K > 0`, `k ≥ 1`, `b > 0`,
`u_R ≥ 0`), Lean's conventions apply: `x / 0 = 0` for the divisions by `K`, `k` and `k + b u_R`,
and `deriv` is `0` at a point where `G` is not differentiable in `v`, which can only be one with
`k + b u_R = 0`.
