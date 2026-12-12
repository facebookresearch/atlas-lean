# The block matrix `((F - V, 0), (-F, -μ 1))`

For parameters `P`, the matrix on
`G ⊕ G` (infected compartments first) with blocks `F - V`, `0`, `-F` and `-μ 1`, where
`F = ngmF P`, `V = ngmV P` and `μ = P.mu`. By `hasFDerivAt_field_dfe` it is the Jacobian of
`field P` at `dfe P` when `P.mu ≠ 0` and every `P.recruit j ≠ 0`.
