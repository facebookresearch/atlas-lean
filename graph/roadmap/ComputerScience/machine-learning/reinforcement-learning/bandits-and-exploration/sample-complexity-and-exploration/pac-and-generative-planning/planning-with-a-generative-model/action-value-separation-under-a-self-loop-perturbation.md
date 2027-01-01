# Action-value separation under a self-loop perturbation

Take two three-layer MDPs with the same first-layer state set $S$, action set $A$ and discount $0<\gamma<1$. Given $0<p<1$ and $\varepsilon>0$, set

$$
\alpha=\frac{2(1-\gamma p)^2\varepsilon}{\gamma^2}.
$$

Assume $p+\alpha\le 1$. Let $Q_0^*$ and $Q_1^*$ denote the optimal action values in $M(p)$ and $M(p+\alpha)$, respectively. At every first-layer pair $z\in S\times A$,

$$
Q_1^*(z)-Q_0^*(z)>2\varepsilon.
$$

## Depends on

- [Three-layer MDPs with self-loops](three-layer-mdps-with-self-loops.md)
- [Q-value of an action](../../../../../../heuristic-search-and-planning/value-iteration/q-value.md)
- [Optimal value of a discounted Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)

## Proof depends on

- [Optimal action values in three-layer MDPs](optimal-action-values-in-three-layer-mdps.md)

## Sources

- M. G. Azar, R. Munos and H. J. Kappen, [*Minimax PAC bounds on the sample complexity of reinforcement learning with a generative model*](https://link.springer.com/content/pdf/10.1007/s10994-013-5368-1.pdf), *Machine Learning* 91 (2013), 325–349, doi:10.1007/s10994-013-5368-1, §4.2 (p. 343) for the two probabilities and the proof of Lemma 17 (p. 346, paragraph following (31)) for the strict separation.
