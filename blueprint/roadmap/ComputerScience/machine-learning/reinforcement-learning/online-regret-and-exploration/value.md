# Value of a Markov policy in a tabular episodic MDP

Let $M$ be an episodic Markov decision
process on a finite set of states $\mathcal{S}$ and a finite set of actions
$\mathcal{A}$ with horizon $H$, whose stages $h = 0, \dots, H - 1$ have rewards
$r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and transition probabilities
$P_h(\cdot \mid x, a)$, and let $\pi = (\pi_0, \dots, \pi_{H-1})$ be a deterministic Markov policy.
For a stage $h \in \{0, \dots, H\}$ and a state $x$, the value of $\pi$ is

$$
V_h^\pi(x) = \mathbb{E}\Big[\sum_{h'=h}^{H-1} r_{h'}(x_{h'}, \pi_{h'}(x_{h'}))
\,\Big|\, x_h = x\Big],
$$

the expectation of the return $\sum_{h'=h}^{H-1} r_{h'}(x_{h'}, \pi_{h'}(x_{h'}))$ under the joint
law of the states $(x_h, \dots, x_H)$ that $\pi$ generates from $x_h = x$, where
$x_{h'+1} \sim P_{h'}(\cdot \mid x_{h'}, \pi_{h'}(x_{h'}))$: the finite sum, over the sequences of
states, of their probability times their return. At $h = H$ the sum in the return is empty.

Stages are numbered from $0$: $V_h^\pi$ here is $V_{h+1}^\pi$ when the stages are numbered
$1, \dots, H$, and $V_H^\pi$ is $V_{H+1}^\pi$.

## Sources

- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably Efficient?*, NeurIPS 2018, Section 2, with stages $1, \dots, H$ and $V_{H+1}^\pi = 0$.
