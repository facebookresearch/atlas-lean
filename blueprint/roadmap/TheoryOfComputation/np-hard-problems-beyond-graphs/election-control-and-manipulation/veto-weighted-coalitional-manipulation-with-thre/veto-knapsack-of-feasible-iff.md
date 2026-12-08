# Knapsack form of the honest totals

The instance `vetoKnapsackOf ws v e₁ e₂` with target
`ws.length + 2` is feasible exactly when some sublist `s` of `ws` satisfies `v < e₁ + s.sum` and
`v < e₂ + (ws.sum - s.sum)`.
