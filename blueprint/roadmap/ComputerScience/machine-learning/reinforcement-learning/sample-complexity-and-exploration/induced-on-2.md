# The induced MDP is stochastic

Let $M$ be a Markov decision process with a finite set $X$
of states and transition probabilities $P(x, a, y)$ in an ordered field, and let $S \subseteq X$.
If every $P(x, a, y)$ is nonnegative and $\sum_y P(x, a, y) = 1$ for every state $x$ and action
$a$, then the induced MDP $M_S$ on $S$ and the absorbing state $s_0$ has the same two
properties: its rows are probability distributions on $S \cup \{s_0\}$.

## Sources

- M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine Learning* 49 (2002), 209–232, Definitions 1 and 9, which define $M_S$ as a Markov decision process, with a finite list of actions $a_1, \dots, a_k$ and real transition probabilities; the source leaves the row sums unchecked. The statement here needs no finiteness of the actions.
