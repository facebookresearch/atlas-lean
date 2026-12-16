# Optimistic optimization

Optimization of a function $f \colon \mathcal X \to \mathbb{R}$ from its values at points chosen one after another,
with a hierarchical partition of $\mathcal X$ given to the algorithm. Following the optimistic principle, the algorithms
expand the cells that may contain a maximizer, given the values seen so far and an assumption on the smoothness of $f$
around a maximizer, and they return a point whose loss is bounded through the near-optimality dimension, a measure of
the quantity of near-optimal points. The pages below set up the partitions, the assumptions and the dimension; the
algorithms are in the subfolders [Deterministic case](deterministic/README.md) and
[Stochastic case](stochastic/README.md), and their use for planning from a state of a deterministic system is in
[Optimistic planning](optimistic-planning/README.md). Bandits with infinitely many arms drawn from a reservoir,
which the monograph cited below treats among its extensions to many arms (Section 1.2.1), are in
[Infinitely many-armed bandits](infinitely-many-armed-bandits/README.md).

- [Hierarchical partition](hierarchical-partition.md)
- [Each point lies in exactly one cell of each depth](each-point-lies-in-one-cell-of-each-depth.md)
- [Exploration trees](exploration-trees.md)
- [Expanded nodes of an exploration tree](expanded-nodes.md)
- [Depth of a finite set of nodes](depth-of-a-finite-set-of-nodes.md)
- [An exploration tree is finite](exploration-trees-are-finite.md)
- [Number of expanded nodes of an exploration tree](number-of-expanded-nodes.md)
- [Semi-metric](semi-metric.md)
- [Open ball of a semi-metric](open-ball-of-a-semi-metric.md)
- [Powers of the Euclidean distance](powers-of-the-euclidean-distance.md)
- [Local smoothness around a maximizer](local-smoothness-around-a-maximizer.md)
- [Bounded diameters of the cells](bounded-diameters.md)
- [Well-shaped cells](well-shaped-cells.md)
- [Set of ε-optimal points](epsilon-optimal-points.md)
- [Near-optimality condition](near-optimality-condition.md)
- [Near-optimality dimension](near-optimality-dimension.md)
- [Loss of a returned point](loss.md)
- [Loss when the maximum is attained](loss-when-the-maximum-is-attained.md)
- [Number of near-optimal cells at a given depth](number-of-near-optimal-cells.md)
- [Deterministic case](deterministic/README.md)
- [Stochastic case](stochastic/README.md)
- [Optimistic planning](optimistic-planning/README.md)
- [Infinitely many-armed bandits](infinitely-many-armed-bandits/README.md)

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances
  in Neural Information Processing Systems 24 (NeurIPS 2011).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  [From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning](https://hal.science/hal-00747575v5)), Chapters 3, 4 and 5.
