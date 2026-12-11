# Coupled Estimates

For `n : ℕ`, truncation levels `k : Fin m → ℕ` and reals `g a : Fin m → ℝ`, the condition that
for every locus `i`, `a i = (n g i - (1 - ∑_{j ≠ i} a j) k i) / (n - k i)` (the right side read as
`0` when `n = k i`). With `g i` the truncated form at locus `i`, these are the `m` linear equations
of Shi, Kichaev and Pasaniuc's Equation 10 for the local estimates `a`.
