# Single-stage deviation reward in the SAIR activation–migration game

At the social state
`(π, d)`, the reward
`Q[s, z, a, z̃](π, d) = r[s, z, a, z̃] + α ∑_{s⁺, z⁺} p[s⁺, z⁺ | s, z, a, z̃](π, d) V[s⁺, z⁺](π, d)`
of action `(a, z̃)` in state `(s, z)`, with `V = value θ π d`: CSLibExt's `stochQValue` of `π` in
`mdp θ π d` with discount `α`, which is the `qValue` of `V`.

## Sources

- E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section II.E, equation (7).
