# Optimal action value of a tabular episodic MDP

Let $M$ be an episodic Markov decision
process on a finite set of states $\mathcal{S}$ and a finite set of actions $\mathcal{A}$ with
horizon $H$, whose rewards and transition probabilities may depend on the stage
$h = 0, \dots, H - 1$, and write $Q_h^\pi(x, a)$ for the action value at stage
$h \in \{0, \dots, H - 1\}$, state $x$ and action $a$ of a deterministic Markov policy
$\pi = (\pi_0, \dots, \pi_{H-1})$: the reward $r_h(x, a)$ plus the expected sum of the rewards
from stage $h + 1$ on, after action $a$ in state $x$ at stage $h$. The optimal action value is

$$
Q_h^\star(x, a) = \sup_\pi Q_h^\pi(x, a),
$$

the supremum over the finitely many deterministic Markov policies.

Stages are numbered from $0$: $Q_h^\star$ here is $Q_{h+1}^\star$ when the stages are numbered
$1, \dots, H$.

## Sources

- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably Efficient?*, NeurIPS 2018, Section 2, Eq. (2.1), which defines $Q_h^\star$ as $r_h + P_h V_{h+1}^\star$ instead, and $V_h^\star$ as the supremum of the values over the policies.
