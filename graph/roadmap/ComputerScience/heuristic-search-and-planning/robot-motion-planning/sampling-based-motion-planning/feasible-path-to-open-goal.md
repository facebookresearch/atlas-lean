# Feasible path to an open goal region

Let $d\ge 2$ be an integer and let $U\subseteq(0,1)^d$ be Euclidean-open. Set $F=\overline U$, with closure taken in $\mathbb R^d$. Fix a start $x_0\in F$ and a goal region $G\subseteq F$ that is open in the subspace topology of $F$. A path is a continuous map $\sigma:[0,1]\to\mathbb R^d$ of finite total variation, where $\operatorname{TV}(\sigma)$ is the supremum of $\sum_{i=1}^{m}\|\sigma(t_i)-\sigma(t_{i-1})\|_2$ over finite partitions $0=t_0<\cdots<t_m=1$ with $m\ge 1$, and $\|\cdot\|_2$ is the Euclidean norm. A path is collision-free if its image lies in $F$. It is feasible for $(F,x_0,G)$ if it is collision-free, starts at $x_0$, and ends in the Euclidean closure $\overline G$. The endpoint need not belong to $G$ itself.

## Depends on

- [Is Goal Rel Open](../../../not-yet-classified/robust-feasibility/is-goal-rel-open.md)

## Proof depends on

None.

## Sources

- S. Karaman and E. Frazzoli, "Sampling-based Algorithms for Optimal Motion Planning", The International Journal of Robotics Research (2011), author manuscript at https://people.eecs.berkeley.edu/~pabbeel/cs287-fa15/optreadings/rrtstar.pdf, Section 2.1, Definition 1, manuscript p. 6.
