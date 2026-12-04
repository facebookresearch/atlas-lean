---
declaration: theorem
---

# The ultrafilter criterion for compactness

For any topological space $X$ and subset $K$, the set $K$ is compact if and only if every ultrafilter $\mathcal V$ on $X$ with $K\in\mathcal V$ converges to some point of $K$.

## Proof sketch

Use the verified compactness characterization by nontrivial filters and their cluster points. Refining to an ultrafilter turns a cluster point into convergence, and the converse follows by ultrafilter refinement of any nontrivial confined filter. The supporting equivalence is complete in the pinned library.

## Sources

- The mathlib community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/Compact.lean#L137), isCompact_iff_ultrafilter_le_nhds and isCompact_iff_ultrafilter_le_nhds', lines137–150.
