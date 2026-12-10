# The least solution lies below every solution

If the assignment `σ` solves the list of
constraints `cs`, then `leastSolution cs ≤ σ`: for every variable `x`,
`leastSolution cs x ⊆ σ x`.
