# Linear realizability in the leaking complete graph

For every member $M_{a^\star}$ of the [leaking complete graph family](leaking-complete-graph-mdp.md), all stages share the same coefficient vector $(1,v_{a^\star})$ for the optimal action values. Specifically, for every integer $1\le h\le H$, every state $s\in\{s_1,\ldots,s_m,f\}$, and every action $j\in[m]$,

$$
Q_h^\star(s,j)=\langle\phi(s,j),(1,v_{a^\star})\rangle.
$$

## Depends on

- [Leaking complete graph MDP](leaking-complete-graph-mdp.md)

## Proof depends on

None.

## Sources

- Yuanhao Wang, Ruosong Wang, and Sham M. Kakade, "An Exponential Lower Bound for Linearly-Realizable MDPs with Constant Suboptimality Gap", Advances in Neural Information Processing Systems 34 (NeurIPS 2021), arXiv:2103.12690v2, Section 4.1, Lemma 2 and equations (1)–(2), pp. 6–7.
