# Optimal action value

Let `stages : Fin H → MDP S A ℝ` be the stage Markov
decision processes of a tabular episodic MDP with finite states and actions. The
optimal action value `Q_h^⋆(x, a) = sup_π Q_h^π(x, a)` is the supremum over the
deterministic Markov policies of the action value; the policy set is finite, so this
is the maximum.
