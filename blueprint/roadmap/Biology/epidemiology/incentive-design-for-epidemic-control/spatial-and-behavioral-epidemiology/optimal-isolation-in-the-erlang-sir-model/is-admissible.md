# Is Admissible

The control `u`, its trajectory `x` and the time `T` are admissible: `0 < T`; `u` is
integrable on `[0, T]` with `0 ≤ u t ≤ u_max` for almost every `t ∈ [0, T]`; `x` is continuous
on `[0, T]` with `x 0 = x₀`, the field `field n β γ (u t) (x t)` is integrable on `[0, T]`, and
`x t = x₀ + ∫ s in 0..t, field n β γ (u s) (x s)` for every `t ∈ [0, T]` (a Carathéodory
trajectory); `T` is the least `t ≥ 0` with `x t (Fin.last n) = ε` (the first extinction time,
attained); and `runningCost n β A (u t) (x t)` is integrable on `[0, T]`.
`IsLeast` specifies the infimum of the hitting set together with attainment, excluding an empty
hitting set. Integrability of the field and cost excludes totalized nonintegrable integrals.
