# First-order conditions

Paths `ĉ`, `E`, `S`, `T`, `k̂`, `λ_S`,
`λ_T`, `λ_k̂` satisfy the first-order conditions on `(a, b)` if, at every time in
the interval, `∂H/∂ĉ = 0`, `∂H/∂E = 0`, `λ̇_S = rλ_S + ∂H/∂S`,
`λ̇_T = rλ_T + ∂H/∂T` and `λ̇_k̂ = rλ_k̂ - ∂H/∂k̂`, where the partial derivatives
are derivatives of the single-variable restrictions of `currentValueHamiltonian`
and `r = effectiveDiscount`. The signs of the first two costate equations reflect
that `λ_S` and `λ_T` enter `H` with a minus sign. By convention, a derivative that
does not exist is taken to be `0`.
