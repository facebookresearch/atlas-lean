# Theorem 1.1, upper bound, for program (P3)

`IsTriangularAPBound alaeiRho`: for every `n`,
all `v q : Fin n → ℝ` with `v i ≥ 0`, `q i ≥ 0` and `∑ q i ≤ 1`, and every real `M` with
`triPriceRev v q p ≤ M` at every positive price `p`, `∑ v i * q i ≤ alaeiRho * M`, where
`alaeiRho = 1 + V(Q⁻¹(1))`.

This bounds the value of the algebraic program (P3); the transfer to regular bidders is
`exAnteRevenue_le_alaeiRho_mul`. It proves only that `alaeiRho` is a bound, not that it is the
least one. The finite certificate `lowerBound_four_of_isTriangularAPBound` gives `2.38 < ρ`.
The source normalizes the optimal anonymous revenue to `1`; here `M` is any bound, and `M = 0`
(every positive price earns `0`) is treated separately.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, Theorem 1.1 (upper bound) and §3.
