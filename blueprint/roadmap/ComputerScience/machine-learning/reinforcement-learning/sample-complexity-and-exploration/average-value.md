# T-step value of a policy pair in a fixed-sum stochastic game

Let $G$ be a fixed-sum
stochastic game with finitely many states, agent actions and adversary actions, agent payoffs $r$
and transition probabilities $P$. For a start state $s$, an agent policy $\pi$, an adversary
policy $\rho$ and a horizon $T \ge 1$, the value $U(s, \pi, \rho, T)$ is the expected average of
the agent's payoffs over the first $T$ steps:

$$U(s, \pi, \rho, T) = \frac{1}{T} \sum_{h} \mathbb{P}(h) \sum_{i < T} r(s_i, (a_i, b_i)),$$

the sum running over the sequences
$h = (s_0, (a_0, b_0), s_1, \dots, (a_{T-1}, b_{T-1}), s_T)$ of states and joint actions, where
$\mathbb{P}$ is the law (`HistoryPolicy.law` of `toMDP`) of the play from $s_0 = s$ in which, at
each step $i$, the agent and the adversary draw $a_i$ and $b_i$ independently
(`InformationTheory.prodJoint`), from $\pi$ and $\rho$ at the history of the first $i$ steps
with their payoffs recorded, and the next state $s_{i+1}$ is drawn from
$P(s_i, (a_i, b_i), \cdot)$. That is, $U(s, \pi, \rho, T)$ is the $T$-step return
`HistoryPolicy.truncatedDiscountedValue` of `toMDP` with discount $1$, divided by $T$.

## Sources

- Brafman and Tennenholtz (2002), p. 217; that the two players draw their actions independently is a convention of this definition, which the source does not state.
