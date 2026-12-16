# Value of a policy in the SAIR activation–migration game

At the social state `(π, d)`,
the value `V(π, d)` of the agent states: CSLibExt's `stochValue` of `π` in `mdp θ π d` with
discount `α`, which is the value (`mrpValue`) of the Markov reward process with transition matrix
`P[s⁺, z⁺ | s, z](π, d) = ∑_{a, z̃} π[a, z̃ | s, z] p[s⁺, z⁺ | s, z, a, z̃](π, d)`
(`policyKernel`) and reward `R[s, z](π) = ∑_{a, z̃} π[a, z̃ | s, z] r[s, z, a, z̃]`
(`policyReward`), defined there as the fixed point of `V ↦ R(π) + α P(π, d) V`.

## Sources

- E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section II.C, equation (1) (the matrix `P`), and Section II.E (`R`, and `V` by its recursion and equation (6)).
