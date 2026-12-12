# Infection-state transitions of the SAIR activation–migration game

At the social state
`(π, d)`, a policy `π` and a distribution `d` over the agent states `(s, z)`, the number
`infectionProb θ π d s z a s'` is the entry `P[s' | s, z, a](π, d)` of the infection-state
transition law of an agent in state `s` and zone `z` with activation degree `a`:
* from `S`, to `S` it is `q_z ^ a` and to `A` it is `1 - q_z ^ a`, where
  `q_z = 1 - β_A γ^A_z - β_I γ^I_z`, `γ^s_z = e^s_z / (e_z + ε)`,
  `e^s_z = d[s, z] ∑_{a', z̃} a' π[a', z̃ | s, z]` is the mass of activity of state `s` in zone
  `z` and `e_z = ∑_s e^s_z` that of zone `z` (with `q_z ^ 0 = 1`);
* from `A`, to `I` it is `δ^I_A`, to `U` it is `δ^U_A` and to `A` it is `1 - δ^I_A - δ^U_A`;
* from `I`, to `R` it is `δ^R_I` and to `I` it is `1 - δ^R_I`;
* from `U`, to `R` it is `δ^R_U` and to `U` it is `1 - δ^R_U`;
* from `R`, to `R` it is `1`;
and it is `0` for every other pair `(s, s')`.

## Sources

- E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section II.C, the masses of activity, equations (3) and (4), and the transitions after them.
