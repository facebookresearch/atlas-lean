# Stationary equilibrium of the SAIR activation–migration game

A social state `(π, d)`,
a policy `π` (any probability vector over the actions in each agent state) and a probability
vector `d` over the agent states, with `π[· | s, z] ∈ B_{s,z}(π, d)` (`bestResponse`) for every
agent state `(s, z)` and `d = d P(π, d)`, that is
`d[s⁺, z⁺] = ∑_{s, z} d[s, z] P[s⁺, z⁺ | s, z](π, d)` for every `(s⁺, z⁺)`, where `P(π, d)` is
`policyKernel (mdp θ π d) π`. The policy need not satisfy `SharesUnawarePolicy`.

## Sources

- E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section III, Definition 2, conditions (SE.1) and (SE.2). The source's policies also satisfy `π[· | S, z] = π[· | A, z] = π[· | U, z]` (Section II.B), which this definition does not require.
