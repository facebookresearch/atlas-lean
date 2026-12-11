# Restricting a degree-preserving map to the zero pieces

Let $A$ and $B$ be unital semirings with families of additive submonoids $(A_i)_{i\in I}$ and $(B_i)_{i\in I}$ indexed by the same additive monoid. In each family the zero-degree piece contains the unit, and multiplying an element of degree $i$ by one of degree $j$ gives an element of degree $i+j$. Suppose $f:A\to B$ is a unital semiring homomorphism satisfying $f(A_i)\subseteq B_i$ for every $i$. Its restriction

$$f_0:A_0\longrightarrow B_0,\qquad a\longmapsto f(a),$$

is a unital semiring homomorphism. No direct-sum decomposition or order on $I$ is needed: the input already lies in $A_0$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [GradedRingHom.gradedZeroRingHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/RingHom.lean#L269 "GradedRingHom.gradedZeroRingHom").
