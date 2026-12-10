# Sampled State append cons

For a mutation tree `T`, fitnesses `F`, `ε : ℝ`, event times `t`, a sampling time `τ`, lists
`L₁`, `L₂` of nodes, a node `e` and a state-time pair `xs`,
`sampledState T F ε t τ (L₁ ++ e :: L₂) xs` equals
`sampledState T F ε t τ L₂ (step T F ε t (run T F ε t L₁ xs) e)`.
