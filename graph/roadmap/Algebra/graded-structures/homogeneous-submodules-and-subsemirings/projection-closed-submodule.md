# A submodule closed under all degree projections

Let $A$ be a unital semiring and $M$ a left $A$-semimodule. Suppose the underlying additive commutative monoid of $M$ is an internal direct sum of additive submonoids $M_j$ indexed by a set $J$ with decidable equality. Write $x_j\in M_j$ for the component of $x\in M$, viewed in $M$. An $A$-submodule $N$ of $M$ is **homogeneous** for this decomposition if $x\in N$ implies $x_j\in N$ for every $j\in J$. No grading on the scalar semiring and no addition law on the set $J$ are needed to define this property.

## Sources

- R. Hazrat, [*Graded Rings and Graded Grothendieck Groups*](https://arxiv.org/pdf/1405.5071v4), arXiv:1405.5071v4 (2 February 2016), §§1.2.1–1.2.2, pp. 33–34, for the direct-sum description of a graded submodule over a ring graded by an abelian group. The exposition starts with right modules and explicitly notes the left-module analogue on p. 34. The pinned predicate needs only the additive decomposition of the ambient semimodule.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.IsHomogeneous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Submodule.lean#L52 "Submodule.IsHomogeneous").
