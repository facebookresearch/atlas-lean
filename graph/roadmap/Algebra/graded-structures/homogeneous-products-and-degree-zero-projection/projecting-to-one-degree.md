# Additive projection onto a homogeneous component

Let $A$ be a unital semiring, not necessarily commutative, internally graded by an additive monoid $I$ with decidable equality. Its additive monoid is the direct sum of additive submonoids $A_i$: every $x\in A$ has a unique finitely supported decomposition $x=\sum_j x_j$, with $x_j\in A_j$. The unit belongs to $A_0$ and $A_i A_j\subseteq A_{i+j}$, in the indicated order. For $i\in I$ the homogeneous projection is the additive endomorphism

$$\pi_i:A\longrightarrow A,\qquad x\longmapsto x_i,$$

where $x_i$ is viewed back in $A$ and is zero if the degree is absent. Its codomain here is the ambient semiring's additive monoid, not the subtype $A_i$.

## Related results

- [The natural homogeneous projection selects one term](https://github.com/facebookresearch/atlas-lean/blob/5bc947b5211863f265b7b36d80889d52f3c2c83e/graph/roadmap/Algebra/graded-structures/monoid-algebras-as-graded-direct-sums/extracting-a-natural-component.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, (20.1), p. 116, for the decomposition by nonnegative degrees of a commutative ring. The pinned definition allows unital semirings and an index monoid that need not be commutative.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [GradedRing.proj](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Basic.lean#L98 "GradedRing.proj").
