# Optimal action values in three-layer MDPs

Let $M(u)$ be a three-layer MDP with $K,L\ge 1$, self-loop probability $u\in[0,1]$ and discount $0\le\gamma<1$. Write $V^*$ for its optimal discounted value and $Q^*$ for the action value against $V^*$. For every first-layer state $x\in S$ and action $a\in A$, let $y_z$ be the state reached from $z=(x,a)$. Then

$$
Q^*(x,a)=\gamma V^*(y_z)=\frac{\gamma}{1-\gamma u}.
$$

## Depends on

- [Three-layer MDPs with self-loops](three-layer-mdps-with-self-loops.md)
- [Q-value of an action](../../../../../../heuristic-search-and-planning/value-iteration/q-value.md)
- [Optimal value of a discounted Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)

## Proof depends on

- [The optimal value solves the Bellman optimality equation](../../../../../../heuristic-search-and-planning/value-iteration/bellman-optimal-value.md)

## Sources

- M. G. Azar, R. Munos and H. J. Kappen, [*Minimax PAC bounds on the sample complexity of reinforcement learning with a generative model*](https://link.springer.com/content/pdf/10.1007/s10994-013-5368-1.pdf), *Machine Learning* 91 (2013), 325–349, doi:10.1007/s10994-013-5368-1, §4.2, Figure 1 (p. 342) and the first display on p. 343, with $u$ denoting $p_M$.
