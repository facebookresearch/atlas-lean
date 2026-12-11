# Stage Chain

`z` is a `k`-stage chain from `x₀`: `z 1` solves `z₁' = IX - r * z₁` with `z₁ 0 = x₀`, and
for `2 ≤ j ≤ k`, `z j` solves `z_j' = r * (z_{j-1} - z_j)` with `z_j 0 = 0`, each in the sense of
`ODESolution`.
