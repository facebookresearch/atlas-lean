# Matrix form of a synchronous linear TD(0) update

Fix a deterministic policy $\pi:S\to U$ on a Markov decision process with finite
state space $S$ and action set $U$. Take a fixed batch of $m\ge1$ transitions
under $\pi$. For $1\le i\le m$ let $s_i$ be the starting state,
$z_i$ the successor and $r_i\in\mathbb R$ the observed reward. Let $r$ be the column
of rewards. With real discount factor $\gamma$ and feature columns $\phi(s)\in\mathbb R^d$,
write $F,G\in\mathbb R^{m\times d}$ for the matrices whose rows at index $i$ are
$\phi(s_i)^\top$ and $\phi(z_i)^\top$, respectively.

For weights $w\in\mathbb R^d$ and learning rate $\eta>0$, the synchronous TD(0)
step that **sums** the temporal-difference increments computed at $w$ satisfies

$$
w+\eta\sum_{i=1}^m\phi(s_i)
\bigl(r_i+\gamma\phi(z_i)^\top w-\phi(s_i)^\top w\bigr)
=\bigl(I_d+\eta F^\top(\gamma G-F)\bigr)w+\eta F^\top r,
$$

where $I_d$ is the identity matrix. The sampling distribution for the starting
states is arbitrary.

## Depends on

- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Deterministic policy as a stochastic policy](../../stochastic-policies-and-discounted-occupancy/of-det.md)
- [Reward–transition kernel](../../distributional-reinforcement-learning/return-distributions-and-policy-evaluation/reward-and-transition-kernel-mdp.md)

## Proof depends on

None.

## Sources

- R. Schoknecht and A. Merke, [*Convergent Combinations of Reinforcement Learning with Linear Function Approximation*](https://proceedings.neurips.cc/paper_files/paper/2002/file/cd3afef9b8b89558cd56638c3631868a-Paper.pdf), Advances in Neural Information Processing Systems 15 (NIPS 2002), §§1–2, PDF pp. 2–3, (2)–(3) and the matrix identities immediately following (3) (fixed transition data and summed update).
