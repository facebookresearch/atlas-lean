# Pairing t sum le U sum

With `[LinearOrder α]`, for `ot : RoseTree (Op α)` satisfying
`wf pairingAmortized ot`,
`cost_sum pairingAmortized ot ≤ U_sum pairingAmortized ot`.
Here `cost_sum` and `U_sum` sum the assigned `costOp` and `UOp`
values over the history `ot`.
(The shared framework theorem `t_sum_le_U_sum`, instantiated at
`pairingAmortized`.)
