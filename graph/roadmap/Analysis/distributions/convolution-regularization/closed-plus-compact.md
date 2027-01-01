# The sum of a closed set and a compact set is closed

Let $G$ be a topological group written additively, not necessarily commutative or Hausdorff. If $A\subseteq G$ is closed and $K\subseteq G$ is compact, then the set

$$
A+K=\{a+k:a\in A,\ k\in K\}
$$

is closed in $G$.

## Sources

- Mathlib, `Mathlib.Topology.Algebra.Group.Pointwise`, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, lines 236–240: `IsClosed.add_right_of_isCompact`, the additive form of `IsClosed.mul_right_of_isCompact`.
