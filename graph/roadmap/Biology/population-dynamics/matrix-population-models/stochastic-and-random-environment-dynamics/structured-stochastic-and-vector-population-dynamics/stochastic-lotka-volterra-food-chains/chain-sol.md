# Solution of the system (1.3)

For `j ≤ n`, `x⁽ʲ⁾ = M⁻¹b`, where `M` is the matrix and
`b` the right-hand side of (1.3) and `M⁻¹` is Mathlib's total matrix inverse: the inverse of
`M` when `det M` is a unit, and `0` otherwise, in which case `x⁽ʲ⁾ = 0`.
