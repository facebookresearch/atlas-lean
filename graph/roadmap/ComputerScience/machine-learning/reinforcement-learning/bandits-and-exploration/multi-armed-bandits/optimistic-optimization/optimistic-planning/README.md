# Optimistic planning

Planning from a state of a deterministic system with finitely many actions and discounted rewards in $[0, 1]$, with a
budget of node expansions in the tree of action sequences that start from that state. Uniform planning expands the tree
depth by depth. Optimistic planning (OPD) expands a node of largest upper bound on its value, as
[DOO](../deterministic/doo.md) does on a hierarchical partition; its loss is bounded through the depth of its tree, and
it decreases faster when few nodes of each depth are nearly optimal.

- [Planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md)
- [Loss of a recommended action](loss-of-a-recommended-action.md)
- [Policies that recommend near-optimal actions are near-optimal](policies-that-recommend-near-optimal-actions.md)
- [Uniform planning](uniform-planning.md)
- [Loss of uniform planning](loss-of-uniform-planning.md)
- [Optimistic planning for deterministic systems (OPD)](opd.md)
- [Loss of OPD in terms of the depth of its tree](loss-of-opd.md)
- [Loss of OPD when few nodes are nearly optimal](loss-of-opd-when-few-nodes-are-nearly-optimal.md)

## Sources

- J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances in Reinforcement Learning
  (EWRL 2008), Lecture Notes in Computer Science, Springer, 2008, pp. 151–164,
  [DOI 10.1007/978-3-540-89722-4_12](https://doi.org/10.1007/978-3-540-89722-4_12); author copy
  [HAL hal-00830182v1](https://hal.science/hal-00830182v1), with the page numbers of that copy.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129; author copy
  [HAL hal-00747575v5](https://hal.science/hal-00747575v5), Section 5.1.
