# Optimistic planning for deterministic systems (OPD)

OPD explores the [planning tree](planning-tree-of-a-deterministic-system.md) from a state $x$ of a deterministic system
with action set $A$ through expanded trees $T_0 \subseteq T_1 \subseteq \cdots$. The tree $T_0 = \{\emptyset\}$ contains
only the root, and $T_{n+1}$ is $T_n$ together with one node $a \in S(T_n)$ such that $b_{T_n}(a) \ge b_{T_n}(a')$ for
every $a' \in S(T_n)$. After $n$ rounds it recommends an action $a(n) \in A$ whose node of depth one has the largest
value of $u_{T_n}$. The node chosen among those of largest b-value, and the action chosen when several have the largest
u-value, may be picked by any rule that is a function of what the algorithm has computed so far: the nodes of the
current expanded tree and of its frontier, their states, and the rewards collected along them.

## Depends on

- [Planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md)

## Proof depends on

None. This page is a definition.

## Sources

- J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances in Reinforcement Learning
  (EWRL 2008), Lecture Notes in Computer Science, Springer, 2008, pp. 151–164,
  [DOI 10.1007/978-3-540-89722-4_12](https://doi.org/10.1007/978-3-540-89722-4_12); author copy
  [HAL hal-00830182v1](https://hal.science/hal-00830182v1), with the page numbers of that copy: Section 4.1, Algorithm 2
  (p. 8).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129; author copy
  [HAL hal-00747575v5](https://hal.science/hal-00747575v5): Section 5.1.5, Algorithm 1 (p. 96).
