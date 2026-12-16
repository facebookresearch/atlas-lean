# Crosstalk recursion for the states of concurrent repeated games

For real weights `w i j`,
a real crosstalk rate `γ`, real numbers `p i` and `q i` (the parameters of player `i`'s reactive
strategy), real states `y i j` and real previous co-player states `z i` of `N` players, the next
state of player `i` towards player `j` is
`(1 - w i j) y i j + w i j c i j`, where
`c i j = (1 - γ) (y j i p i + (1 - y j i) q i) + γ (z j p i + (1 - z j) q i)`.

The source's Eq. (1) computes, by this formula, the probability that player `i` is in state `C`
towards player `j` at time `t + 1`, when `w i j` is the probability that players `i` and `j`
meet in a round, `(p i, q i) ∈ [0, 1]²` and `γ ∈ [0, 1]`, `y i j` is that probability at time
`t`, and `z i` is the probability that player `i` is in state `C` towards its previous co-player
at time `t`.

## Sources

- J. G. Reiter, C. Hilbe, D. G. Rand, K. Chatterjee and M. A. Nowak, Nature Communications 9 (2018), 555, Methods, Eq. (1).
