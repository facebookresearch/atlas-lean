# The Shapley value shares each dividend equally among its coalition

For every game `v`
on a finite set of players and every player `i`,
`φ_i(v) = ∑_{T ∋ i} α_T(v) / |T|`, where `α_T(v) = mobiusCoeff v T` is the coefficient of the
unanimity game `u_T` in `v` (`game_expansion`, `mobiusCoeff_unique`). The coefficients may be
negative; only nonempty coalitions contain `i`, so no division by zero occurs.
