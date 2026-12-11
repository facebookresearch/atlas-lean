# One Shapley payoff from a table

Walk all coalitions; for each, decide `i ∈ S` and, if
so, add `wt[|S|] (t S - t (S \ {i}))` to the running sum.
