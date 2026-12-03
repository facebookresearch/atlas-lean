# The convex hull of a Minkowski sum is the sum of the convex hulls

Let $E$ be a real vector space and $A, B \subseteq E$. Then

$$\operatorname{conv}(A + B) = \operatorname{conv}(A) + \operatorname{conv}(B),$$

where $S + T = \{s + t : s \in S,\ t \in T\}$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

None beyond the statement prerequisites: $A + B$ is the image of $A \times B$ under the linear map $(a, b) \mapsto a + b$, convex hulls commute with linear images, and

$$\operatorname{conv}(A \times B) = \operatorname{conv}(A) \times \operatorname{conv}(B).$$

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `convexHull_add`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Combination.lean#L476-L477. Mathlib states it over ordered fields, which covers $\mathbb R$.
