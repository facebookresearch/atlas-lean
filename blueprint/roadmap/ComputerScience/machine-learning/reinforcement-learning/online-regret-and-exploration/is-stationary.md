# Stationary episodic Markov decision process

Let $M$ be an episodic Markov decision process
on a countable set of states $\mathcal{S}$ and a finite set of actions $\mathcal{A}$ with horizon
$H$, whose rewards $r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and transition probabilities
$P_h(\cdot \mid x, a)$ may depend on the stage $h$. Then $M$ is stationary, or time-homogeneous,
if one Markov decision process on $\mathcal{S}$ and $\mathcal{A}$, with a reward $r(x, a)$ and
transition probabilities $P(x, a, y)$ in $\mathbb{R}$, is the Markov decision process of every
stage: $r_h(x, a) = r(x, a)$ and $P_h(y \mid x, a) = P(x, a, y)$ for every stage $h$, all states
$x, y$ and every action $a$.

## Sources

- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably Efficient?*, NeurIPS 2018, footnote 2 ($P_1 = \dots = P_H$); M. G. Azar, I. Osband and R. Munos, *Minimax Regret Bounds for Reinforcement Learning*, ICML 2017, PMLR 70, Section 2 and Assumption 1 (one transition distribution and one deterministic reward in $[0, 1]$ for all stages).
