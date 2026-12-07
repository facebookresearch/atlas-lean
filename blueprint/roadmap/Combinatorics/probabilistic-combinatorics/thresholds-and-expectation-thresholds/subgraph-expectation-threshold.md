# Subgraph Expectation Threshold

The infimum of densities in `[0, 1]` at which every subgraph of `H` has expected copy count
at least `1/2`. Each subgraph is counted on its own vertex set, including any isolated vertices.
If no density qualifies, the defining set is empty and Lean's real `sInf` returns `0`.
