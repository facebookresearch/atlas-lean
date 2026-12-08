# The endemic equilibrium is locally asymptotically stable in `ℝ^ι`

Let `P` be parameters of
the activity-driven SIS epidemic with the hypotheses of `dbmf_threshold` and
`δ + β (d_avg + d_max) ≤ 1`, with `d_avg` and `d_max` as in `dbmf_mapsTo_box`, and let `x* ≠ 0`
be in the box `[0, 1]^ι` with `f x* = x*`, where `f` is the DBMF map (`dbmfMap`); by
`dbmf_threshold` there is such an `x*` exactly when `ρ(F) > 1`, and it is the endemic
equilibrium. Then `x*` is locally asymptotically stable for perturbations anywhere in `ℝ^ι`: for
every `ε > 0` there is `η > 0` such that every `x : ι → ℝ` with `‖x - x*‖ < η` (the sup norm) has
`‖f^[k] x - x*‖ < ε` for all `k`, and there is `η > 0` such that every orbit starting at a state
`x : ι → ℝ` with `‖x - x*‖ < η` tends to `x*`. `dbmf_threshold` states this for orbits starting
in the box.

Derived here, not the source's: Proposition 4.4 of A. R. Hota, T. Sneh and K. Gupta,
arXiv:2011.00445v2, calls `x*` asymptotically stable, with domain of attraction
`[0, 1]^{|D|} \ {0}`, without defining stability.
