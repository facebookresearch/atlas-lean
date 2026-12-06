# Trajectory probability

Let `stages : Fin H → MDP S A ℝ` be the stage Markov
decision processes of a tabular episodic MDP with finite states and actions, let
`π : Fin H → S → A` be a deterministic Markov policy, and fix a stage
`h : Fin (H + 1)` and a state `x`. For a continuation `τ : Fin (H - h) → S` of the
future states `(x_{h+1}, …, x_H)`, the trajectory probability is the product over the
`H - h` remaining stages of the transition probabilities along `τ` under `π`.
