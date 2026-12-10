# Is Stationary Solution

`π` is a stationary solution of the chemical master equation of the stochastic reaction
network `crn` on the state space `S`: `π ≥ 0`, `π` vanishes off `S`, `∑_x π(x) = 1`, and at every
`x ∈ S` the flux out `π(x) ∑_j a_j(x)` equals the flux in `∑_j π(w_j) a_j(w_j)` over the reactions
`j` with `prod_j ≤ x`, where `w_j = x - prod_j + src_j` is the state from which reaction `j` leads
to `x` and `a_j` is the propensity of `crn`.
