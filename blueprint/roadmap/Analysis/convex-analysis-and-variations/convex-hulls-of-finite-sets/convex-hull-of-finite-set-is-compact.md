# The convex hull of a finite set is compact

Let $E$ be a real topological vector space, that is, addition and scalar multiplication are continuous. If $F \subseteq E$ is finite, then $\operatorname{conv}(F)$ is compact.

## Depends on

None beyond the definitions on this page.

## Proof depends on

None beyond the statement prerequisites: $\operatorname{conv}(F)$ is the image of the compact standard simplex in $\mathbb R^F$ under the continuous map $\lambda \mapsto \sum_{f \in F} \lambda_f f$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `Set.Finite.isCompact_convexHull`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Topology.lean#L367-L371. Mathlib states it over ordered topological fields with compact closed intervals, which covers $\mathbb R$.
