# Grid Loop

For zero cells the result is `true`. With `k + 1` cells and accumulator `acc`, first check
`(k + 1) / den * D k + acc ≤ A`, then check the remaining `k` cells with accumulator
`C k / den + acc`. Thus each cell uses the rounded tail bounds above it.
The implication from a passing loop to all its cell inequalities is `gridLoop_spec`.
