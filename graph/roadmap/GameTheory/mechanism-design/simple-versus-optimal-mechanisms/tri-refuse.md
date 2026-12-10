# Tri Refuse

The triangular refusal formula: `0` if `p ≤ 0`; otherwise `1` if `p > v`; otherwise
`(1-q)p / ((1-q)p + vq)`. The first case takes precedence, so `triRefuse (-2) q (-1) = 0` for
every `q` although `-1 > -2`. For `v ≥ 0` and `0 ≤ q ≤ 1`, the parameters of Jin, Lu, Tang and
Xiao (§2.1), it is the probability `Pr[b < p]` that a buyer with the triangular law `TRI(v, q)`
refuses the price `p`. For `v > 0` and `0 < q < 1`, the paper gives the closed CDF as
`(1-q)p / ((1-q)p + vq)` on `[0, v)` and `1` from `v` on.
Refusal is the strict lower tail because a tie accepts, so for `v > 0` the value at `p = v`
is `1 - q` (`triRefuse_self`); at `v = 0` the price `0` gives `0` for every `q`, as for the point
mass at `0`. The source posts nonnegative prices; at a negative price the value `0` is still
`Pr[b < p]`, since the values are nonnegative. For other parameters it need not be a probability:
`triRefuse 1 2 1` is `-1`.
