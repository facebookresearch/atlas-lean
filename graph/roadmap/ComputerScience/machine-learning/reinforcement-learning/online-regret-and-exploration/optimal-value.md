# Optimal value of a tabular episodic MDP

Let $M$ be an episodic Markov decision process on a
finite set of states $\mathcal{S}$ and a finite set of actions $\mathcal{A}$ with horizon $H$, whose
rewards and transition probabilities may depend on the stage $h = 0, \dots, H - 1$, and write
$V_h^\pi(x)$ for the value at stage $h \in \{0, \dots, H\}$ and state $x$ of a deterministic Markov
policy $\pi = (\pi_0, \dots, \pi_{H-1})$, the expected sum of the rewards from stage $h$ on. The
optimal value is

$$
V_h^\star(x) = \sup_\pi V_h^\pi(x),
$$

the supremum over the finitely many deterministic Markov policies. When there is no such policy (a
state and a stage, but no action), it is $0$, by the convention that an empty supremum of real
numbers is $0$.

Stages are numbered from $0$: $V_h^\star$ here is $V_{h+1}^\star$ when the stages are numbered
$1, \dots, H$.

## Sources

- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably Efficient?*, NeurIPS 2018, Section 2; M. G. Azar, I. Osband and R. Munos, *Minimax Regret Bounds for Reinforcement Learning*, ICML 2017, PMLR 70, Section 2, for one transition distribution.
