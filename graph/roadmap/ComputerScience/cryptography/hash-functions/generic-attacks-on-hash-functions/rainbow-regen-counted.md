# Rainbow Regen Counted

Sequential regeneration of the chain from `x₀`: examine its first `t` points in
order, computing `f` once per point for both the preimage check and the next step.
Returns the preimage found, if any, with the number of `f`-evaluations spent.
