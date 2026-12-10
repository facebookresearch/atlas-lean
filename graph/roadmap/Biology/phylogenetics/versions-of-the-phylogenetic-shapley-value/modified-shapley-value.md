# Modified Shapley Value

Modified Shapley value of taxon `a`: the sum in Shapley's formula for `pdGame X T`
restricted to coalitions with `|S| ≥ 2`, that is, the sum over the coalitions `S ∋ a` with
`|S| ≥ 2` of `shapleyWeight n |S| * (PD(S) - PD(S ∖ {a}))`, `n` the number of taxa.
