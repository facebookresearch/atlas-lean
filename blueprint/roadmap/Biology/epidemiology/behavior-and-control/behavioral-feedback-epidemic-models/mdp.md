# The Markov decision process of the SAIR activation–migration game at a social state

At
the social state `(π, d)`, the decision process of one agent, with states `(s, z)` and actions
`(a, z̃)` (an activation degree and a destination zone), as a
`Cslib.Algorithms.Lean.MarkovDecision.MDP`: action `(a, z̃)` in state `(s, z)` earns
`r[s, z, a, z̃] = o[a] - c[s, z, a] - c_mig 1{z̃ ≠ z} - c_dis 1{s = I}` and leads to `(s', z')`
with weight `p[s', z' | s, z, a, z̃](π, d) = P[s' | s, z, a](π, d) 1{z' = z̃}`, where
`P[s' | s, z, a](π, d)` is `infectionProb θ π d s z a s'`.

## Sources

- E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section II.C, equation (2) and the zone transitions after it, and Section II.D, equation (5) and the rewards defined there.
