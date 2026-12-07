# Harvested logistic trajectory

The explicit logistic solution `logistic Λ κ C₀`
(`MathlibExt.Biology.Dynamics.Logistic.logistic`) with `Λ = λ - d` and `κ = KΛ/λ`. For
`λ, d, K, C₀ > 0` with `λ ≠ d`, `logistic_harvesting_nonidentifiable` states (not proved
here) that it is the trajectory of `dC/dt = λC(1 - C/K) - dC`, `C(0) = C₀`; Simpson and
Maclaren (2024), Eq. (3), take `λ, d > 0`.
