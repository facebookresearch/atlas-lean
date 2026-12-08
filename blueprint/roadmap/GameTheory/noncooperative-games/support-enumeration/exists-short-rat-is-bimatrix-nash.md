# Short rational Nash equilibria

Every explicit bimatrix game `G` has a Nash equilibrium
`(σ, τ)` with rational weights `x`, `y` and rational expected payoffs `u`, `v`. Write
`K = (9 * G.size + 8) ^ 2`. Each weight's absolute numerator and denominator use at most `K` bits
each. Each payoff's absolute numerator uses at most `2K + 1` bits and its denominator uses at
most `2K` bits. The total size of `(x, y, u, v)` is at most `(2 * G.size + 4) * (2K + 1)`, a
polynomial in `G.size`.
