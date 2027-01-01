# The two-step task as a Markov decision process

For every [action](two-step-action.md) $a$ and every [state](two-step-state.md) $s'$ of the two-step task, let $P(s' \mid s_A, a)$ be a real number, the weight of moving from the first-stage state $s_A$ to $s'$ under $a$. The two-step task with these weights is the [Markov decision process](../../../../../ComputerScience/heuristic-search-and-planning/value-iteration/mdp.md) with these states and actions whose reward is $0$ for every state and action and whose transition values are

$$
p(s, a, s') = \begin{cases}
P(s' \mid s_A, a) & \text{if } s = s_A \text{ and } s' \in \{s_B, s_C\},\\
0 & \text{otherwise.}
\end{cases}
$$

Any real weights are allowed. In the task they are probabilities, with $P(s_B \mid s_A, a) + P(s_C \mid s_A, a) = 1$. The second-stage states have no outgoing transitions, and the reward received at the second stage is not part of this process.

## Sources

- introduced here, for the transition structure of the two-step task of W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090, Methods, "Computational model", which is stated there with the first-stage reward `r₁ = 0` and transition probabilities `P(s' | s_A, a)` to the second-stage states.
