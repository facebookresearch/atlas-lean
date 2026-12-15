# Average state of a player in the crosstalk model

For real weights `w i j` and real states
`y i j` of `N` players, the average state of player `i` is Mathlib's center of mass
`Finset.univ.centerMass (w i) (y i) = (∑ l, w i l)⁻¹ * ∑ k, w i k * y i k` of its states with
weights `w i k`, with the convention `0⁻¹ = 0`, so that it is `0` when `∑ l, w i l = 0`. It is
the source's `∑ k, (w i k / w̄ i) y i k`, where `w̄ i = ∑ l, w i l` (`averageState_eq_sum`).

When `w i j` is the probability that players `i` and `j` meet in a round, `w̄ i > 0`, and
`y i k` is the stationary probability that player `i` is in state `C` towards player `k`, this is
the source's expression for the stationary probability that player `i` is in state `C` towards
its previous co-player.

## Sources

- J. G. Reiter, C. Hilbe, D. G. Rand, K. Chatterjee and M. A. Nowak, Nature Communications 9 (2018), 555, Methods, "Analytical derivation of steady-state payoffs" (the steady-state `y_i`).
