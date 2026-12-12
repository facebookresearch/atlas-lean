# Homogeneous submodules in a compatibly graded semimodule

Let $A=\bigoplus_{i\in I} A_i$ be a unital semiring internally graded by an additive monoid $I$ with decidable equality. The pieces are additive submonoids, $1\in A_0$, and $A_i A_j\subseteq A_{i+j}$; neither the product in $A$ nor addition in $I$ is required to commute. Let $M=\bigoplus_{j\in J}M_j$ be a left $A$-semimodule internally decomposed into additive submonoids, with decidable equality on $J$. Fix an operation $I\times J\to J$, written $(i,j)\mapsto i+_v j$, for which $A_i M_j\subseteq M_{i+_v j}$. A homogeneous submodule in these data consists of an $A$-submodule $N\subseteq M$ and the condition that every component of every element of $N$ belongs to $N$. Scalar multiplication is by all of $A$, not just by its degree-zero part.

## Sources

- R. Hazrat, [*Graded Rings and Graded Grothendieck Groups*](https://arxiv.org/pdf/1405.5071v4), arXiv:1405.5071v4 (2 February 2016), §§1.2.1–1.2.2, pp. 33–34, for the direct-sum description of a graded submodule over a ring graded by an abelian group. The exposition starts with right modules and explicitly notes the left-module analogue on p. 34. The pinned structure permits semirings and separate scalar and module index types.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousSubmodule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Submodule.lean#L64 "HomogeneousSubmodule").
