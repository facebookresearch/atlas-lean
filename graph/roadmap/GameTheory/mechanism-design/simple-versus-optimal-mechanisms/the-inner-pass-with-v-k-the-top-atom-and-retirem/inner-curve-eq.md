# Inner Curve Eq

`innerCurveEq rr vv d ub i` is `rr i` if `d i ≤ 0`, `fun _ => 0` if `0 < d i` and `buyerPot
(rr i) (vv i) ≤ d i`, and `diminishCurve (rr i) (d i) ub` otherwise.
