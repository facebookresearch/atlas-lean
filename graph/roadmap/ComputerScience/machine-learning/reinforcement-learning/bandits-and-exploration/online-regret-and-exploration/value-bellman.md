# Bellman equations and value bounds of a Markov policy in a tabular episodic MDP

Let $M$ be an episodic Markov decision process on a finite set of states $\mathcal{S}$ and a finite
set of actions $\mathcal{A}$ with horizon $H$, whose stages $h = 0, \dots, H - 1$ have rewards
$r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and transition probabilities
$P_h(\cdot \mid x, a)$, and let $\pi = (\pi_0, \dots, \pi_{H-1})$ be a deterministic Markov
policy, with value $V_h^\pi$ for $h \le H$ and action value $Q_h^\pi$ for $h < H$: the expected
sums of the rewards from stage $h$ on, under the law of the states that $\pi$ generates, with the
action $a$ at stage $h$ for $Q_h^\pi(x, a)$. Write
$[P_h V](x, a) = \sum_{y \in \mathcal{S}} P_h(y \mid x, a) V(y)$ for
$V : \mathcal{S} \to \mathbb{R}$. Then:

1. $Q_h^\pi = r_h + P_h V_{h+1}^\pi$, that is,
   $Q_h^\pi(x, a) = r_h(x, a) + \sum_y P_h(y \mid x, a) V_{h+1}^\pi(y)$ for all $h < H$, $x$
   and $a$;
2. $V_h^\pi(x) = Q_h^\pi(x, \pi_h(x))$ for all $h < H$ and $x$;
3. $V_H^\pi(x) = 0$ for every $x$;
4. $0 \le V_h^\pi(x) \le H - h$ for all $h \le H$ and $x$.

Stages are numbered from $0$. With the stages numbered $1, \dots, H$, parts 1 and 2 hold for
$h \le H$, part 3 reads $V_{H+1}^\pi \equiv 0$ and part 4 reads $0 \le V_h^\pi \le H - h + 1$.

## Sources

- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably Efficient?*, NeurIPS 2018, Section 2, Eq. (2.1), for parts 1 to 3, with the stages numbered $1, \dots, H$; no cited source states part 4, which follows from the rewards lying in $[0, 1]$.
