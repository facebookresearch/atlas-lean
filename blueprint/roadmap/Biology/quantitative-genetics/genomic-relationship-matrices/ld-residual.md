# Ld Residual

The LD residual of marker `j`: `x - B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ x))`, where `x` is column `j` of `X`
and `B = predecessorMatrix X P j` keeps every row of `X` and the columns indexed by `P j`. The
inverse is Mathlib's matrix inverse, which is `0` when `Bᵀ * B` is singular, so the residual is then
`x` itself.
