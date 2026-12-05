# The continuous image of a compact space is compact

Let $X$ be a compact topological space, $Y$ any topological space, and $f:X\to Y$ continuous. Its range $f(X)$ is a compact subset of $Y$ with the subspace topology. Neither surjectivity of $f$ nor Hausdorffness of $Y$ is needed. Without surjectivity this says nothing about compactness of all of $Y$.

## Sources

- James R. Munkres, *Topology*, 2nd ed. (2000), §26, Theorem 26.5. See also [Gardner, §26, p. 6](https://faculty.etsu.edu/gardnerr/5357/notes/Munkres-26.pdf#page=6).
- [`isCompact_range`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/Compact.lean#L968 "isCompact_range"), the range of a map with compact domain.
