# History of a fixed-sum stochastic game

In a two-player stochastic game with states in
$S$, agent actions in $A$ and adversary actions in $B$, a history of length $t \in \mathbb{N}$
consists of $t$ steps, each a triple of a state $s_i$, a joint action $(a_i, b_i)$ and the payoffs
$(x_i, y_i) \in \mathbb{R} \times \mathbb{R}$ of the agent and of the adversary, followed by the
state $s_t$ reached. As in `MarkovDecision.History`, it is stored as $s_0$ followed by the $t$
pairs $(((a_i, b_i), (x_i, y_i)), s_{i+1})$; a history of length $0$ is a state.

## Sources

- Brafman and Tennenholtz (2002), p. 217, where the histories of length $t$ form $(S \times A^2 \times R)^t \times S$.
