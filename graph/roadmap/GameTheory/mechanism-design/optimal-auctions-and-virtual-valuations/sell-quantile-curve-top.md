# Top-endpoint selling quantile

Under `OddsData u Y` (`0 < u`, `Y` nonnegative,
nondecreasing and convex on `(0, u)`, with `Y(p) → 0` as `p → 0⁺`),
`sellQuantile (curveOfOdds u Y) u = sInf ((fun p => 1 / (1 + Y p)) '' Ioo 0 u)`.
See `valueLaw_real_Ici_curve_top` for the `Pr[value ≥ u]` form.
