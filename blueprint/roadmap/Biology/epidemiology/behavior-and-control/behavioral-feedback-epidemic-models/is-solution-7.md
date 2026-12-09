# Solution of the multigroup adaptive NIMFA model

`(y, z)` is a solution on `[0, ∞)`: the
state `(y(t), z(t))` is feasible for every `t ≥ 0`, and each prevalence `y_i` and each link density
`z_ij` is differentiable at every `t > 0` and right-differentiable at `0` (derivative within
`[0, ∞)` at every `t ≥ 0`), with derivative given by `prevalenceRate` and `linkRate` at
`(y(t), z(t))`.
