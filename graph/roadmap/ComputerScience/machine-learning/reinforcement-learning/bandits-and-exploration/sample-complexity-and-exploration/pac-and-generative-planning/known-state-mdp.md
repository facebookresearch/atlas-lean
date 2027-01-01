# Induced MDP on a set of states

Let $M$ be a Markov decision process with a finite set
$X$ of states, actions $a$, and rewards $r(x, a)$ and transition values $P(x, a, y)$ in a
commutative additive monoid $K$ with a one, such as $\mathbb{R}$, and let $S \subseteq X$. The
induced MDP $M_S$ has the states of $S$ and one new state $s_0$, and the actions of $M$. For
$i, j \in S$ and every action $a$:

* its rewards are $r_S(i, a) = r(i, a)$ and $r_S(s_0, a) = 0$;
* its transition values are $P_S(i, a, j) = P(i, a, j)$,
  $P_S(i, a, s_0) = \sum_{y \in X \setminus S} P(i, a, y)$, $P_S(s_0, a, s_0) = 1$ and
  $P_S(s_0, a, j) = 0$.

So $M_S$ keeps the transitions of $M$ between states of $S$, sends every other transition from
$S$ to $s_0$, and $s_0$ is absorbing. No condition is imposed on $r$ and $P$. The sets $X$ and $S$
may be empty, when $M_S$ has the one state $s_0$, and the set of actions may be empty or
infinite.

## Remarks

For a finite set of states and transition probabilities in an ordered field, [the induced MDP is stochastic](../induced-on-2.md) when $M$ is. For finitely many states and actions, nonnegative real rewards and stochastic real transition probabilities, [returns in the known-state MDP are at most the true returns](../induced-on-return-le.md), from the same state in $S$, for the same horizon and the same discount factor $\gamma \ge 0$ (or for the average return), when the policy of $M_S$ acts as the policy of $M$ along histories in $S$. The set $S$ of the source's algorithm is the set of [known states](../known-states.md).

The source's claims beyond the statement above. Kearns and Singh's Definition 9 also makes the payoffs of $M_S$ deterministic, with zero variance, even where the payoffs of $M$ are random, and it notes that $s_0$ is absorbing, that the transitions of $M$ between states of $S$ are kept and that every other transition is sent to $s_0$ (p. 222). The sentence after it says that $M_S$ is induced directly by the true, unknown MDP $M$, so that it keeps the true transition probabilities between the states of $S$ (Section 5.3, p. 222).

## Sources

- M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine Learning* 49 (2002), 209–232, doi:10.1023/A:1017984413808: Definition 9 and the sentence after it (Section 5.3, p. 222).
