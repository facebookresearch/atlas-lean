# Strong LP duality over finite index types

This is
`strong_linear_programming_duality` reindexed from `Fin m` and `Fin n` to arbitrary finite row
and column types `R` and `C`: if `max { c ⬝ᵥ x | x ≥ 0, A *ᵥ x ≤ b }` is feasible and bounded
above, then some primal feasible `x` and some dual feasible `y` (`y ≥ 0`, `c ≤ Aᵀ *ᵥ y`) have
`c ⬝ᵥ x = b ⬝ᵥ y`.
