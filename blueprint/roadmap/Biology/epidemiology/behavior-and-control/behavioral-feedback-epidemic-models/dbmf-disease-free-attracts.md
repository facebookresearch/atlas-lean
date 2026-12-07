# Below the threshold every orbit from the box tends to `0`

Let `P` be parameters of the
activity-driven SIS epidemic with the hypotheses of `dbmf_mapsTo_box`, and let `ρ(F) ≤ 1`, with
`F` and `ρ(F)` as in `dbmf_threshold`. Then every orbit `k ↦ f^[k] x` of the DBMF map `f`
(`dbmfMap`) starting in the box `[0, 1]^ι` tends to `0`. With `dbmf_threshold`, `0` is then
asymptotically stable relative to the box, with domain of attraction the box.

Derived here, not the source's: Proposition 4.4 of A. R. Hota, T. Sneh and K. Gupta,
arXiv:2011.00445v2, states it under `β (d_avg + d_max) ≤ 1`, under which the box need not be
invariant; the proof here, by a Lyapunov function on the compact box, uses the invariance.
