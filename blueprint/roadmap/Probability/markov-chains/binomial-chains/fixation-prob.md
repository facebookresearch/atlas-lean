# Fixation weight of a binomial chain

For parameters `ξ : Fin (N + 1) → ℝ` and
`P = matrix N ξ`, the limit `limUnder atTop fun n => Pⁿ(i, N)` of the `n`-step transition weights
from `i` to `N`, for every real `ξ`; Lean's `limUnder` takes a junk value when the limit does not
exist.

## Sources

- D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), Section 9.2 (absorption probabilities); T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018), 1–35, Section 2, Eq. (3) (the fixation probability `p_N(i)`).
