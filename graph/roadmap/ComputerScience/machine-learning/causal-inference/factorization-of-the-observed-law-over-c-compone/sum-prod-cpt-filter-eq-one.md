# Summed conditional factors over a set equal one

For a Bayesian network on `n` nodes with
values in a finite nonempty type, a set `B` of nodes and an assignment `x` of values to all nodes,
summing `∏ j ∈ B, P_j(y j | parents of j in y)` (the conditional probability tables of the nodes of
`B`) over the assignments `y` that agree with `x` at every node outside `B` gives `1`.
