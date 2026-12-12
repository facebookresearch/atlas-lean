# Pairing Tree t sum le U sum

With `[LinearOrder α]`, for `ot : RoseTree (Op α)` satisfying
`wf pairingTreeAmortized ot`,
`cost_sum pairingTreeAmortized ot ≤ U_sum pairingTreeAmortized ot`.
Here `cost_sum` and `U_sum` sum the assigned `costTree` and `UTree`
values over the history `ot`.
(The shared framework theorem `t_sum_le_U_sum`, instantiated at
`pairingTreeAmortized`.)
