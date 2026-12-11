# Testing membership in a submodule one degree at a time

Let $A$ be a unital semiring and $M$ a left $A$-semimodule. Suppose the underlying additive commutative monoid of $M$ is an internal direct sum of additive submonoids $M_j$ indexed by a set $J$ with decidable equality. Write $x_j\in M_j$ for the component of $x\in M$, viewed in $M$. If $N$ is an $A$-submodule closed under taking components, then for every $x\in M$,

$$x\in N\quad\Longleftrightarrow\quad x_j\in N\ \text{for every } j\in J.$$

The decomposition uses a finitely supported family of components; the test ranges over the entire index set, not necessarily finite.

## Sources

- R. Hazrat, [*Graded Rings and Graded Grothendieck Groups*](https://arxiv.org/pdf/1405.5071v4), arXiv:1405.5071v4 (2 February 2016), §§1.2.1–1.2.2, pp. 33–34, for the direct-sum description of a graded submodule over a ring graded by an abelian group. The exposition starts with right modules and explicitly notes the left-module analogue on p. 34. The equivalence in the general semimodule setting is credited to the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.IsHomogeneous.mem_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Submodule.lean#L56 "Submodule.IsHomogeneous.mem_iff").
