# Truncated Site Descs

Fuel-truncated descendants of one site of state `s` on an edge with rates
`(ν, μ, λ)` and remaining time `t_rem`, reading event `(addr, step)` of site
`site` on noise slice `b`. The next event is the minimum of the substitution,
deletion and insertion clocks (ties broken towards substitution, then
deletion): past the horizon the site survives as `[s]`; substitution flips the
state and continues the same lineage; deletion returns `[]`; insertion draws a
child state, `1` exactly when its draw is below `1/2`, and concatenates the parent's and the
child's descendants in order, on fresh heap addresses. Fuel `0` returns the unresolved site `[s]`;
with all rates zero every site survives unchanged.
