# Frac Linear

The **fractional-linear function** `φ_FL(x; π, ρ) = (ρ + x (1 - π - ρ)) / (1 - x π)`, with
Lean's division (`x / 0 = 0`). For `0 ≤ π < 1` and `0 ≤ ρ ≤ 1` it is, on `[0, 1]`, the generating
function of the modified geometric law with mass `ρ` at `0` and `(1 - ρ) (1 - π) π ^ (k - 1)` at
`k ≥ 1`, the linear-fractional law `linearFractional (1 - π) (1 - ρ)` (`pgf_linearFractional`).
