# Compact subset

Let $K$ be a subset of a topological space $X$. The set $K$ is *compact* if every proper filter on $X$ containing $K$ has a cluster point in $K$: for some $x\in K$, every neighborhood of $x$ meets every member of the filter.

Equivalently, every [open cover of $K$](finite-subcover.md) has a finite subcover. This uses the subspace topology on $K$ and does not require $K$ to be closed or $X$ to be compact or Hausdorff. A [compact space](../../topological-spaces/compact-space.md) is the case $K=X$.

## Sources

- James R. Munkres, *Topology*, 2nd ed. (2000), §26, Lemma 26.1 (open-cover formulation). See also [Gardner, §26, p. 4](https://faculty.etsu.edu/gardnerr/5357/notes/Munkres-26.pdf#page=4).
- [`IsCompact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Defs/Filter.lean#L294 "IsCompact"), filter formulation.
