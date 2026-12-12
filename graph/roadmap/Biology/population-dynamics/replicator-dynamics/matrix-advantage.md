# Payoff difference of two strategies of a matrix game

For a payoff matrix `A` on a
finite set of strategies, `A i j` the payoff of an `i` player against a `j` player, in a
population of `N` individuals, `k` of which play `i` and `N - k` play `j`, each meeting every
other individual once: `Δ(k) = π_i(k) - π_j(k)` with
`π_i(k) = (A i i (k - 1) + A i j (N - k)) / (N - 1)` and
`π_j(k) = (A j i k + A j j (N - k - 1)) / (N - 1)`, with `x / 0` read as `0`. These payoffs are
the fitnesses `MoranGameGraphShapes.fitA N (A i i) (A i j) 1` and
`MoranGameGraphShapes.fitB N (A j i) (A j j) 1` of the two-strategy Moran game at selection
intensity `1`, where fitness is payoff.

## Sources

- B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Supporting Information, Section 1 (the payoffs `π₁(k)`, `π₂(k)` of a `2 × 2` game and their difference, Eq. (1)).
