# Equilibrium of the food chain truncated to its first `j` species

`equilibrium a Γ j k` is entry `k` (zero-based) of `M⁻¹ r`, where `M = equilibriumMatrix a j`
and `r i = correctedGrowth a Γ i` for `i < j`, and `0` when `k ≥ j`.
