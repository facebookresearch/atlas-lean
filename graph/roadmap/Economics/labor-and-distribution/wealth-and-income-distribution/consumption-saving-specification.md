# Consumption Saving Specification

A specification records `consumptionSavingFeasible` as the feasible pairs and
`expectedCRRAUtility` as the objective. A pair is optimal exactly when it is feasible
and its consumption attains the maximum over consumption from all feasible pairs. For
every function `f`, the specification also gives wealth starting at `a₀` and evolving
pointwise by `aₜ₊₁ = Rₜ₊₁(aₜ − f(aₜ)) + yₜ₊₁`. No optimizer is asserted to exist.
