# Relu Sum Agg

ReLU-sum aggregation: apply the linear map, then coordinatewise ReLU, then sum.
Requires `AddCommMonoid E` and `Module ℝ E`. On the empty multiset the value is
zero, the sum of the empty multiset.
