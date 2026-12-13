# Induced MDP on a set of states

Let $M$ be a Markov decision process with a finite set
$X$ of states, actions $a$, and rewards $r(x, a)$ and transition probabilities $P(x, a, y)$ in a
commutative additive monoid $K$ with a one, such as $\mathbb{R}$, and let $S \subseteq X$. The
induced MDP $M_S$ has the states of $S$ and one new state $s_0$, and the actions of $M$. For
$i, j \in S$ and every action $a$:

* its rewards are $r_S(i, a) = r(i, a)$ and $r_S(s_0, a) = 0$;
* its transition probabilities are $P_S(i, a, j) = P(i, a, j)$,
  $P_S(i, a, s_0) = \sum_{y \in X \setminus S} P(i, a, y)$, $P_S(s_0, a, s_0) = 1$ and
  $P_S(s_0, a, j) = 0$.

So $M_S$ keeps the transitions of $M$ between states of $S$, sends every other transition from
$S$ to $s_0$, and $s_0$ is absorbing. No condition is imposed on $r$ and $P$. The sets $X$ and $S$
may be empty, when $M_S$ has the one state $s_0$, and the set of actions may be empty or
infinite.

## Remarks

*Stochastic processes, returns and known states.* For a finite set of states and transition probabilities in an ordered field, [the induced MDP is stochastic](../induced-on-2.md) when $M$ is. For finitely many states and actions, nonnegative real rewards and stochastic real transition probabilities, [returns in the known-state MDP are at most the true returns](../induced-on-return-le.md), for a policy of $M_S$ that acts as a policy of $M$ along histories in $S$. The set $S$ of the source's algorithm is the set of [known states](../known-states.md).

The source's claims beyond the statement above. Kearns and Singh write: "Let $M$ be a Markov decision process, and let $S$ be any subset of the states of $M$. The induced Markov decision process on $S$, denoted $M_S$, has states $S \cup \{s_0\}$, and transitions and payoffs defined as follows: • For any state $i \in S$, $R_{M_S}(i) = R_M(i)$; all payoffs in $M_S$ are deterministic (zero variance) even if the payoffs in $M$ are stochastic. • $R_{M_S}(s_0) = 0$. • For any action $a$, $P^a_{M_S}(s_0 s_0) = 1$. Thus, $s_0$ is an absorbing state. • For any states $i, j \in S$, and any action $a$, $P^a_{M_S}(ij) = P^a_M(ij)$. Thus, transitions in $M$ between states in $S$ are preserved in $M_S$. • For any state $i \in S$ and any action $a$, $P^a_{M_S}(is_0) = \sum_{j \notin S} P^a_M(ij)$. Thus, all transitions in $M$ that are not between states in $S$ are redirected to $s_0$ in $M_S$." (Definition 9, p. 222), and: "Definition 9 describes an MDP directly induced on $S$ by the true unknown MDP $M$, and as such preserves the true transition probabilities between states in $S$." (Section 5.3, p. 222).

## Sources

- M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine Learning* 49 (2002), 209–232, doi:10.1023/A:1017984413808: Definition 9 and the sentence after it (Section 5.3, p. 222).
