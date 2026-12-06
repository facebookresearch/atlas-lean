# Regret in reward form as expected loss minus the smallest loss

Fix `k ≥ 1` arms, a horizon
`n`, a real reward table `x` and a policy `π`. With the losses `y_{t,i} = 1 - x_{t,i}` and the arms
`(A_1, …, A_n)` distributed by the action law of `π` on `x`,
`R_n(π, x) = 𝔼[∑_t y_{t,A_t}] - min_i ∑_t y_{t,i}`.
