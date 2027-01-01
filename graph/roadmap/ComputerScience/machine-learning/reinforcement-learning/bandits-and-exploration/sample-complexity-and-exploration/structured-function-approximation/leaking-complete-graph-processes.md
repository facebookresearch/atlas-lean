# Leaking complete graph processes

Let $e \ge 1$, $m \ge 3$ and $H \ge 2$ be integers, and let $v(1), \dots, v(m) \in \mathbb R^e$ be unit vectors with $|\langle v(i), v(j) \rangle| \le \frac16$ for $i \ne j$, and with $\langle v(1), v(j) \rangle = 0$ for $j \ge 2$. For $i \ne j$ let

$$
p(i, j) = \tfrac13 + \langle v(i), v(j) \rangle \in \bigl[ \tfrac16, \tfrac12 \bigr] .
$$

For $a^\ast \in \{2, \dots, m\}$ the *leaking complete graph process* $M_{a^\ast}$ is an [episodic Markov decision process](../../online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md) with the horizon $H$, whose rewards may be negative. Its states are $1, \dots, m$ and a terminal state $f$, its actions are $1, \dots, m$, and every episode starts in the state $1$. The transitions are the same at all stages:

- in the state $i \le m$, an action $j \notin \{i, a^\ast\}$ leads to the state $j$ with probability $p(i, j)$ and to $f$ otherwise;
- in the state $i \le m$, the actions $i$ and $a^\ast$ lead to $f$;
- the state $f$ is absorbing.

The rewards are deterministic. At the stages $h < H$ they are

$$
r(i, j) = - \tfrac13\, p(i, j) \ \ (j \notin \{i, a^\ast\}), \qquad r(i, a^\ast) = p(i, a^\ast) \ \ (i \ne a^\ast), \qquad r(i, i) = \tfrac18 ,
$$

and at the stage $H$ they are $r_H(i, j) = p(i, j) \langle v(j), v(a^\ast) \rangle$ for $j \ne i$ and $r_H(i, i) = \frac18$. In the terminal state, at all stages, the action $1$ has the reward $0$ and the other actions have the reward $-1$.

The *feature map* $\phi$ with values in $\mathbb R \times \mathbb R^e$ is

$$
\phi(i, j) = \bigl( 0,\ p(i, j)\, v(j) \bigr) \ \ (j \ne i), \qquad \phi(i, i) = \bigl( \tfrac18, 0 \bigr), \qquad \phi(f, 1) = 0, \qquad \phi(f, j) = (-1, 0) \ \ (j \ge 2) .
$$

It does not depend on $a^\ast$. Before the stage $H$, the transitions and the rewards at a state $i \le m$ depend on $a^\ast$ only for the action $a^\ast$ itself.

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](../../online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md)

## Proof depends on

None.

## Expansion

A good expansion checks that the transition probabilities are in $[0, 1]$, and compares the construction with the one in the source.

## Sources

- Y. Wang, R. Wang and S. M. Kakade, "An Exponential Lower Bound for Linearly Realizable MDP with Constant Suboptimality Gap", Advances in Neural Information Processing Systems 34 (NeurIPS 2021). Numbers from arXiv:2103.12690v2: Section 4.1 (not read; unverified). <https://arxiv.org/abs/2103.12690v2>, for the construction of a family of this kind. The version with the first vector orthogonal to the others is made here.
