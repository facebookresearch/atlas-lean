# Boost Position

Primed longitudinal position under the standard boost. Physical use requires
`|v| < c`. For `|v| ≥ c`, Physlib's `γ` evaluates to `0`, so this totalized formula returns `0`.

Its value is `boostPosition c v t x = γ*(x-v*t)`, where `c > 0` and
`γ = LorentzGroup.γ(v/c) = 1/Real.sqrt(1-v²/c²)`.
