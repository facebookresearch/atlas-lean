# Failure product filter survivors

For a finite set `s` and `vv i > 0` (`i ∈ s`), letting `active = s.filter (fun i => d i ≤ 0
∨ d i < buyerPot (rr i) (vv i))`, `(∏ i ∈ s, (1 - sellQuantile (innerCurveEq rr vv d ub i) (vv
i))) = ∏ i ∈ active, (1 - sellQuantile (innerCurveEq rr vv d ub i) (vv i))`.
