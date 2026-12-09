# Every orbit from the box other than `0` tends to the endemic equilibrium

Let `P` be
parameters of the activity-driven SIS epidemic with the hypotheses of `dbmf_threshold` and
`δ + β n (d_avg + d_max) / (n - 1) ≤ 1`, with `d_avg` and `d_max` as in `dbmf_mapsTo_box`, and let
`x* ≠ 0` be in the box `[0, 1]^ι` with `f x* = x*`, where `f` is the DBMF map (`dbmfMap`); by
`dbmf_threshold` there is such an `x*` exactly when `ρ(F) > 1`, and it is the endemic
equilibrium. Then every orbit starting in the box at a state other than `0` tends to `x*`. With
`dbmf_threshold`, under whose condition `δ + β (d_avg + d_max) ≤ 1` this one falls, `x*` is then
asymptotically stable relative to the box, with domain of attraction the box without `0`.

Derived here, not the source's: Proposition 4.4 of A. R. Hota, T. Sneh and K. Gupta,
arXiv:2011.00445v2, states it under `δ + β (d_avg + d_max) ≤ 1`, under which the box need not be
invariant (test file); the proof here, which uses that `f` maps the box into itself monotonically,
needs the factor `n / (n - 1)`.
