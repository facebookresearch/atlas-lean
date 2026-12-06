# Population vector at time `t`

`M.population z ω t x` is the number `Z_x(t)` of type-`x`
cells at time `t` of the process started from `z` root cells, built from the steps `ω` by the
jump-chain/holding-time path `JumpHold.path` with holding rate `EventJumpHold.holdRate` of the
event rates. Each step is one event, so holding times separate events rather than changes of
state; at a population vector of total rate `0` the construction uses the holding rate `1` and
keeps the vector. At times `t < 0`, and at or after an explosion time of the step sequence, the
value is the initial population (the conventions of `JumpHold.path`).

## Sources

- M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General framework (`Z_x(t)`).
