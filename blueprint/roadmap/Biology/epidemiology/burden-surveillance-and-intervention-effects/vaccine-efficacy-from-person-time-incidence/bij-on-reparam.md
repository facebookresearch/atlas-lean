# The vaccine efficacy and the control-arm rate parametrize the model

The map
`(e, rp) ↦ ((1 - e) * rp, rp)` is a bijection from the pairs with `e ≤ 1` and `rp > 0` onto the
parameter space of rates `rv ≥ 0`, `rp > 0`. Its inverse is
`(rv, rp) ↦ (vaccineEfficacy rv rp, rp)`, by `vaccineEfficacy_one_sub_mul` and
`one_sub_vaccineEfficacy_mul`.
