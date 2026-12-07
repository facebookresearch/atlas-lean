# Chord Current

The signed current along chord `l` through time `t` of a path `x`: the limit, as `n → ∞`, of
`∑_{k=0}^{n} M.increment l (x (k t / (n + 1))) (x ((k + 1) t / (n + 1)))`, the sum of the chord's
signed increments between consecutive points of the uniform partition of `[0, t]` into `n + 1`
pieces, from `x 0` up to and including `x t` (`limUnder`, so `0` if the limit does not exist).
