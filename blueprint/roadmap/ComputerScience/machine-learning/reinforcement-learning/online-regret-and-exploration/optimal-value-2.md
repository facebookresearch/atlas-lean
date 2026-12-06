# Optimal value

Let `stages : Fin H → MDP S A ℝ` be the stage Markov decision
processes of a tabular episodic MDP with finite states and actions. The optimal value
`V_h^⋆(x) = sup_π V_h^π(x)` at stage `h : Fin (H + 1)` in state `x` is the supremum
over the deterministic Markov policies of the policy value; the policy set is finite,
so this is the maximum.
