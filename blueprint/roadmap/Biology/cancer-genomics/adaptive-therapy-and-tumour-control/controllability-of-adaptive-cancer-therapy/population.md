# Population process of the drug-sanctuary model

`population P n₀ ω t` is the vector of
cell counts of the four types at time `t`, started from `n₀` and built from the steps `ω` by
`JumpHold.path` with the holding rate `λ = EventJumpHold.holdRate (eventRate P)` (the total
event rate `∑_e eventRate P e n` when it is nonzero, `1` otherwise): the jump chain starts at
`n₀` and applies the jump map of each step in turn, its `k`-th holding time is the clock of step
`k` divided by `λ` at its `k`-th state, the jump times are the partial sums of the holding times,
and the value at time `t` is `JumpHold.stateAt` after the least number `n` of jumps whose jump
time exceeds `t`, or `n₀` when no jump time exceeds `t` (from the explosion time of the steps
on). At times `t < 0` the value is `n₀`.

## Sources

- F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142, Materials and Methods ("Generating function approach") and S1 Text, section "Analysis".
