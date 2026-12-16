# Loss of OPD in terms of the depth of its tree

For every deterministic system, initial state and reward function as in the
[planning tree](planning-tree-of-a-deterministic-system.md), with $0 \le \gamma < 1$, every $n \ge 0$ and every choice
of the rules of [OPD](opd.md), the [loss](loss-of-a-recommended-action.md) of OPD after $n$ rounds satisfies

$$
r_n \le \frac{\gamma^{d_n}}{1 - \gamma},
$$

where $d_n$ is the largest depth of a node of the expanded tree $T_n$.

## Depends on

- [Planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md)
- [Loss of a recommended action](loss-of-a-recommended-action.md)
- [Optimistic planning for deterministic systems (OPD)](opd.md)

## Proof depends on

- [Planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md)
- [Optimistic planning for deterministic systems (OPD)](opd.md)
- [Tail of a geometric series](../../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)

## Sources

- J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances in Reinforcement Learning
  (EWRL 2008), Lecture Notes in Computer Science, Springer, 2008, pp. 151–164,
  [DOI 10.1007/978-3-540-89722-4_12](https://doi.org/10.1007/978-3-540-89722-4_12); author copy
  [HAL hal-00830182v1](https://hal.science/hal-00830182v1), with the page numbers of that copy: Section 4.2, Theorem 2
  (p. 8).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129; author copy
  [HAL hal-00747575v5](https://hal.science/hal-00747575v5): Section 5.1.5, the analysis before equation (5.5) and that
  equation (pp. 96–97), whose argument proves the bound.
