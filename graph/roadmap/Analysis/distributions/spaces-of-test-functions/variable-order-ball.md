# Variable Order Ball

The ball testing partial derivatives through the point-dependent order `1 / ε x`. For test
functions `f` and `g` on `Ω`, `g` lies in `variableOrderBall Ω f ε` exactly when, for every
`x ∈ Ω` and every multi-index `α` of total order `∑ i, α i ≤ 1 / ε x`, the norm of the mixed
partial derivative `mixedPartial α (g - f)` at `x` is strictly less than `ε x`.
