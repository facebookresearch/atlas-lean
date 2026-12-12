# Linear Fractional

The `(p, r)`-**linear-fractional law** on `ℕ`: `P(ξ = 0) = 1 - r` and
`P(ξ = k) = r p (1 - p) ^ (k - 1)` for `k ≥ 1`, a mixture of a point mass at `0` and a geometric
law on `{1, 2, …}`. Defined for `0 < p ≤ 1` and `0 ≤ r ≤ 1`; for other parameters it is the point
mass at `0` (`linearFractional_apply` gives the masses). Its generating function
`1 - r + r p s / (1 - (1 - p) s)` on `[0, 1]` and its mean `r / p` are standard facts that this
definition does not state.
