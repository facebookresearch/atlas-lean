# Is Stationary Solution

`π` is a stationary solution of the chemical master equation: a nonnegative
function supported on `S` with total mass one (`HasSum π 1`) satisfying, at every
state `x ∈ S`, the flux-balance form of `πQ = 0`: the outflow
`π x * ∑ j, a j x` equals the inflow `∑ π(pred) * a(pred)` over the reactions
with `prod j ≤ x`, each with its unique predecessor `predState N j x`.
Given predecessor uniqueness and propensities that vanish without reactants,
this is exactly `πQ(x) = ∑ y, π y * q y x = 0` with the rate matrix
`q(x,y) = ∑ j, a j x * (1_{x+v_j}(y) - 1_x(y))`.
