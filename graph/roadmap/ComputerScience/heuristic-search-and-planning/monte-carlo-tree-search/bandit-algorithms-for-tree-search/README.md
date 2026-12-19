# Bandit algorithms for tree search

Searching a binary tree of depth $D$ for a leaf of largest mean reward, by running trajectories from the root and
choosing at each node a child of largest upper bound, following P.-A. Coquelin and R. Munos (UAI 2007). Flat UCB runs
UCB on the leaves; modified UCT scales its confidence terms with the remaining depth, so that its bounds exceed the
values of the nodes with high probability; BAST adds a smoothness term that caps the bounds of the nodes whose leaves
have close values.

- [Bandit tree search on a binary tree](bandit-tree-search.md)
- [Flat UCB](flat-ucb.md)
- [Pseudo-regret of Flat UCB](pseudo-regret-of-flat-ucb.md)
- [Modified UCT](modified-uct.md)
- [Pseudo-regret of modified UCT](pseudo-regret-of-modified-uct.md)
- [BAST, the bandit algorithm for smooth trees](bast.md)
- [Visit counts of BAST](visit-counts-of-bast.md)
- [Pseudo-regret of BAST for exponential smoothness](pseudo-regret-of-bast-for-exponential-smoothness.md)
