# Value

Backward Bellman formula for `n` periods remaining, using the measure `μ` at each step.
At zero periods it is the terminal cost. For one more period at stock `x`, apply `adjustedValue`
to the post-order cost and subtract `c * x`. The formula is an attained minimum over levels
`y ≥ x` under the hypotheses of `finiteHorizon_optimalSS`, not for arbitrary inputs.
