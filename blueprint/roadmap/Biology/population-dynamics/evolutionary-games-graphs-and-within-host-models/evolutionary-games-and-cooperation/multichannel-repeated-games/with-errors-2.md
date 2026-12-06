# Strategy with implementation errors in a multichannel game

For an error rate
`ε ∈ [0, 1]`, `withErrors ε σ` plays the action profile `a'` in round `t` after the history `h`
with probability `∑ a, σ.play t h a * ∏ k, e (a k) (a' k)`, where `e x y = 1 - ε` if `x = y` and
`e x y = ε` otherwise: the player intends the profile `a` that `σ` prescribes, and each intended
action, in each game, is implemented as the opposite action independently with probability `ε`.
The history the strategy reads consists of the implemented actions.

## Sources

- K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, Nature Communications 11 (2020), 3885, Methods, "Multichannel games", and Supplementary Note 2 (errors with a uniform probability `ε`).
