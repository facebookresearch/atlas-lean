# Action value of a Markov policy

Let `stages : Fin H → MDP S A ℝ` be the stage
Markov decision processes of a tabular episodic MDP with finite states and actions,
and let `π : Fin H → S → A` be a deterministic Markov policy. The action value
`Q_h^π(x, a)` is the expected sum of the rewards from stage `h` on when the first
action is fixed to `a`: the value of the policy that plays `a` at stage `h` in state
`x` and follows `π` at every other stage and state.
