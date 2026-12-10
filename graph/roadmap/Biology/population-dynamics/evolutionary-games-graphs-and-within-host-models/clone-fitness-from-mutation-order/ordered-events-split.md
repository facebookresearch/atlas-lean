# Ordered Events split

For a permutation `μ` of the nodes with `μ 0 = 0` and a node `i ≠ 0`, `orderedEvents μ`
splits at `i`'s position: it equals
`(orderedEvents μ).take (μ i - 1) ++ i :: (orderedEvents μ).drop (μ i)`.
