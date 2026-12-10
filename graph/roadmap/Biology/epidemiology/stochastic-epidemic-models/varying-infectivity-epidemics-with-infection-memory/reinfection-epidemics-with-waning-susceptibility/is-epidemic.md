# Is Epidemic

A nonexplosive epidemic with infection counts `B_k(t)`, infection times `τ_{k,i} ∈ [0, ∞]`
and marks `(e_{k,i}, θ_{k,i})` (a profile mark and a threshold): `B` and `τ` are measurable, and
for each `N > 0`, almost surely, for every individual `k`: `τ_{k,0} = 0` and the infection times
are nondecreasing, strictly increasing while finite; for `t ≥ 0`,
`τ_{k,B_k(t)} ≤ t < τ_{k,B_k(t)+1}`, so `B_k(t)` is the current infection and `t - τ_{k,B_k(t)}`
its age; and after a finite `τ_{k,i}` the next infection time is reached exactly when the
accumulated hazard `∫_{τ_{k,i}}^t γ(e_{k,i}, r - τ_{k,i}) F(r) dr`, with `F` the force of
infection of `populationState`, reaches the threshold `θ_{k,i}`, the integrand being integrable.
Infinite infection times mean that no further infection occurs. The laws and independence of the
marks are hypotheses of the theorem.
