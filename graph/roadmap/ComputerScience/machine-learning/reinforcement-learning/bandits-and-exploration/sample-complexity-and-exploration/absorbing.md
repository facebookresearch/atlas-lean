# Absorbing-state MDP

Let $M$ be a Markov decision process with states $S$, actions $A$,
rewards $r(t, a)$ and transition probabilities $P(t, a, t')$ in a ring $K$ (no condition is
imposed on them), let $\gamma \in K$, let $s$ be a state and let $u \in K$. The $s$-absorbing
MDP $M_{s,u}$ has the states and actions of $M$. In state $s$, every action $a$ has reward
$r_{s,u}(s, a) = (1 - \gamma) u$ and transition probabilities $P_{s,u}(s, a, s) = 1$ and
$P_{s,u}(s, a, t') = 0$ for every state $t' \ne s$. In every state $t \ne s$, the rewards and
transition probabilities are those of $M$: $r_{s,u}(t, a) = r(t, a)$ and
$P_{s,u}(t, a, t') = P(t, a, t')$.

## Sources

- A. Agarwal, S. Kakade and L. F. Yang, "Model-Based Reinforcement Learning with a Generative Model is Minimax Optimal", Proceedings of the Thirty Third Conference on Learning Theory, PMLR 125 (2020), 67–83, Section 4.2, which defines $M_{s,u}$ for a finite discounted MDP with rewards in $[0, 1]$ and a real number $u$.
