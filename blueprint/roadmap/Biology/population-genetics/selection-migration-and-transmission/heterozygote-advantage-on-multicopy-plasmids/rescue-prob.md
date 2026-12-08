# Rescue Prob

The rescue probability `1 - exp (-Λ)` of a homozygous wild-type population of initial size
`N0` declining at rate `|s_min|`, with per-copy mutation rate `u` and establishment probability
`P_est`, where `Λ = ∫₀^∞ u n P_est λ_0 N(t) dt` with `λ_0 = 1 + s_min` and
`N(t) = N0 e^{s_min t}`. Dewan and Uecker (2025, Eq. (6)) treat the successful mutations as a
Poisson process of intensity `u n P_est λ_0 N(t)` and obtain the rescue probability as the
probability `1 - exp (-Λ)` that it has a point.
