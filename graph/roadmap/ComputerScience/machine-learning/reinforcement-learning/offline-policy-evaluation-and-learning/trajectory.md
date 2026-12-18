# Trajectory of a Markov decision process over a finite horizon

For a type $S$ of states, a
type $A$ of actions and a horizon $H \in \mathbb{N}$, a trajectory
$\tau = (s_1, a_1, r_1, \ldots, s_H, a_H, r_H, s_{H+1})$ consists of states
$s_1, \ldots, s_{H+1} \in S$, actions $a_1, \ldots, a_H \in A$ and real rewards
$r_1, \ldots, r_H$. Steps are indexed from $0$: `state t` is $s_{t+1}$ for $t \le H$, and
`action t` and `reward t` are $a_{t+1}$ and $r_{t+1}$ for $t < H$.

## Sources

- N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement Learning*, ICML 2016, arXiv:1511.03722v3, §3.1.
