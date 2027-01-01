# Cladogram law under exchangeable speciation and extinction

**Theorem (Aldous, Section 5.1, p. 30, rule (*) and the statement following it).** Fix a sequence of positive population sizes $n_0,\ldots,n_k$, where $k$ is the number of steps and consecutive sizes differ by one. At each step, choose a species uniformly from the current population using fresh randomness independent of previous choices. At a decrease, remove the chosen species; at an increase, split its lineage into two daughter lineages. Let $A$ be the event that all $n_k$ species present at step $k$ descend from the same species at step $0$, and suppose $A$ has positive probability.

On $A$, form the cladogram by pruning branches with no descendant at step $k$, rooting at the most recent common ancestor of the final species, and suppressing vertices with exactly one child. Retain only the unlabeled rooted binary tree, without times or ranks; for $n_k=1$, use the single-vertex tree. Conditional on $A$, this cladogram has the same law as the unlabeled rooted tree obtained by repeatedly merging a uniformly chosen pair of lineages from $n_k$ lineages down to one and forgetting the order of the mergers.

In particular, the growth-only schedule $(1,2,\ldots,n_k)$ gives the Yule (Markov) model. Since it starts with one species, $A$ is certain, so its cladogram law is the same as that of random joining without conditioning.

## Depends on

- [Random joining](../random-joining.md)

## Sources

- D. J. Aldous, Stochastic models and descriptive statistics for phylogenetic trees, from Yule to today, Statist. Sci. 16 (2001), Section 5.1, p. 30, rule (*) and the statement following it. <https://doi.org/10.1214/ss/998929474>
