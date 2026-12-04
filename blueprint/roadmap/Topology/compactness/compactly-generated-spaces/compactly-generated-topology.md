# Compact-Hausdorff generation of a topology

Fix universes $u,w$. For a space $X$ with underlying type in $w$, its $u$-compactly generated topology $k_uX$ is the finest topology on the same set for which every originally continuous map $f:K\to X$ from a $u$-small compact Hausdorff space remains continuous. Equivalently, $A\subseteq X$ is open in $k_uX$ exactly when $f^{-1}(A)$ is open for every such $K,f$. This is the final topology of the evaluation map from the disjoint union of all these compact probes.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/CompactlyGeneratedSpace.lean), TopologicalSpace.compactlyGenerated; lines 59–70.
