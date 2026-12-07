# Optimal Markov policies exist in a tabular episodic MDP

Let $M$ be an episodic Markov
decision process on a finite set of states $\mathcal{S}$ and a nonempty finite set of actions
$\mathcal{A}$ with horizon $H$, whose rewards and transition probabilities may depend on the stage
$h = 0, \dots, H - 1$. Write $V_h^\pi(x)$ for the value at stage $h \in \{0, \dots, H\}$ and
state $x$ of a deterministic Markov policy $\pi = (\pi_0, \dots, \pi_{H-1})$, the expected sum of
the rewards from stage $h$ on, and $V_h^\star(x) = \sup_\pi V_h^\pi(x)$ for the optimal value. Then
some deterministic Markov policy $\pi$ attains the optimal value at every stage and state:
$V_h^\pi(x) = V_h^\star(x)$ for all $h \in \{0, \dots, H\}$ and $x \in \mathcal{S}$.

Stages are numbered from $0$: $V_h$ here is $V_{h+1}$ when the stages are numbered $1, \dots, H$.

## Sources

- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably Efficient?*, NeurIPS 2018, Section 2, with stages $1, \dots, H$; M. G. Azar, I. Osband and R. Munos, *Minimax Regret Bounds for Reinforcement Learning*, ICML 2017, PMLR 70, Section 2, for one transition distribution. Both state it without proof.
