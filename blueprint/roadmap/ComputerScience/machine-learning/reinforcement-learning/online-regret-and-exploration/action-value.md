# Action value of a Markov policy in a tabular episodic MDP

Let $M$ be an episodic Markov
decision process on a finite set of states $\mathcal{S}$ and a finite set of
actions $\mathcal{A}$ with horizon $H$, whose stages $h = 0, \dots, H - 1$ have rewards
$r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and transition probabilities
$P_h(\cdot \mid x, a)$, and let $\pi = (\pi_0, \dots, \pi_{H-1})$ be a deterministic Markov policy.
For a stage $h \in \{0, \dots, H - 1\}$, a state $x$ and an action $a$, the action value of $\pi$ is

$$
Q_h^\pi(x, a) = r_h(x, a) + \mathbb{E}\Big[\sum_{h'=h+1}^{H-1} r_{h'}(x_{h'}, \pi_{h'}(x_{h'}))
\,\Big|\, x_h = x, a_h = a\Big],
$$

where the expectation is under the joint law of the states $(x_{h+1}, \dots, x_H)$ that follow
action $a$ in state $x$ at stage $h$: $x_{h+1} \sim P_h(\cdot \mid x, a)$, and
$x_{h'+1} \sim P_{h'}(\cdot \mid x_{h'}, \pi_{h'}(x_{h'}))$ for $h < h' < H$. It is the finite
sum, over the sequences of states, of their probability times their return.

Stages are numbered from $0$: $Q_h^\pi$ here is $Q_{h+1}^\pi$ when the stages are numbered
$1, \dots, H$.

## Sources

- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably Efficient?*, NeurIPS 2018, Section 2, with stages $1, \dots, H$.
