# Is Solution

`x` solves `ẋ = f(x, u(t), p)` from `x(0) = ξ` on `[0, ∞)` with values in `X`: `x` is continuous
on `[0, ∞)` and maps it into `X`, and for every `t ≥ 0` the map `τ ↦ f(x(τ), u(τ), p)` is interval
integrable on `[0, t]` and `x(t) = ξ + ∫₀ᵗ f(x(τ), u(τ), p) dτ`. In integral form, input jumps need
no derivative at the switching times. Local integrability is explicit to exclude the totalized value
of an undefined integral. Nothing is required at negative times.
