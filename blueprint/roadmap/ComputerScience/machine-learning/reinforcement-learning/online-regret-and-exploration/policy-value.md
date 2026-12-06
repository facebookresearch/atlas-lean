# Value of a Markov policy

Let `stages : Fin H → MDP S A ℝ` be the stage Markov
decision processes of a tabular episodic MDP with finite states and actions, and let
`π : Fin H → S → A` be a deterministic Markov policy. The value `V_h^π(x)` at stage
`h : Fin (H + 1)` in state `x` is the expected sum of the rewards from stage `h` on
under the states that `π` generates: the sum over all continuations
`τ = (x_{h+1}, …, x_H)` of the trajectory probability times the trajectory return.
At the terminal stage `H` the sum of rewards is empty, so the value is `0`.
