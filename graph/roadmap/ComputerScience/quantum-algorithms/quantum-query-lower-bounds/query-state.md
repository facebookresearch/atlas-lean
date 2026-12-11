# State after `t` queries

For matrices `U 0, U 1, …` and an oracle `O` on a finite
register `R` and an initial vector `ψ₀`, `queryState U O ψ₀ 0 = U 0 ψ₀` and
`queryState U O ψ₀ (t + 1) = U (t + 1) (O (queryState U O ψ₀ t))`: the state after the unitary
that follows the `t`-th query.
