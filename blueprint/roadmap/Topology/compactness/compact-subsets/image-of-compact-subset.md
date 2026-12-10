# The image of a compact subset under a map continuous on it

Let $X$ and $Y$ be topological spaces, $K\subseteq X$ compact, and $f:X\to Y$ a function whose restriction to $K$ with the subspace topology is continuous. Then $f(K)$ is a compact subset of $Y$. Continuity off $K$ is not required, and no separation axiom on $Y$ is used.

## Sources

- James R. Munkres, *Topology*, 2nd ed. (2000), §26, Theorem 26.5 applied to the restriction to $K$. See also [Gardner, §26, p. 6](https://faculty.etsu.edu/gardnerr/5357/notes/Munkres-26.pdf#page=6).
- [`IsCompact.image_of_continuousOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/Compact.lean#L110 "IsCompact.image_of_continuousOn"), the restriction version.
