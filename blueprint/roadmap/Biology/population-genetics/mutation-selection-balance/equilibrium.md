# Equilibrium

The equilibrium `ȳ` of the mutation–selection equation of Baake, Cordero and Hummel (2018,
eq. (2.3)) for the selection rate `s`, the mutation rate `u` and the probability `ν₀` that a
mutation produces type `0`: `ȳ = (1 + u/s - √((1 - u/s)² + 4 ν₀ u/s)) / 2` for `s ≠ 0`, and
`ȳ = ν₁ = 1 - ν₀` for `s = 0`. For `s ≥ 0`, `u > 0` and `ν₀ ∈ [0, 1]` it lies in `[0, 1]`, is a
zero of the right-hand side `MutationSelectionInteraction.field s 0 u ν₀` of the equation and is
stable in `[0, 1]` (`equilibrium_mem_Icc`, `field_equilibrium`, `stable_equilibrium`).
