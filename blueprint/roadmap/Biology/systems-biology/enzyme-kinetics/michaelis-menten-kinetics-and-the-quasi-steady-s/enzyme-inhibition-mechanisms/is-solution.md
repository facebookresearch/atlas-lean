# Is Solution

A solution of the competitive-inhibition mass-action system on `[0, ∞)`:
`s' = -k₁ e s + k₋₁ c`, `i' = -k₃ e i + k₋₃ y`, `p' = k₂ c`,
`c' = k₁ e s - (k₋₁ + k₂) c`, `y' = k₃ e i - k₋₃ y`, `e' = -c' - y'`.
Deleting `I` and `EI` gives back `MichaelisMenten.IsSolution` with `kb = k₋₁`.
