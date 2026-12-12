# The convex hull of a Minkowski sum is the sum of the convex hulls

Let $\mathbb k$ be a linearly strictly ordered field, $E$ a $\mathbb k$-module (an additive commutative group with a $\mathbb k$-module structure), and $A, B \subseteq E$. Then

$$\operatorname{conv}_{\mathbb k}(A + B) = \operatorname{conv}_{\mathbb k}(A) + \operatorname{conv}_{\mathbb k}(B),$$

where $S + T = \{s + t : s \in S,\ t \in T\}$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `convexHull_add`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Combination.lean#L476-L477.
