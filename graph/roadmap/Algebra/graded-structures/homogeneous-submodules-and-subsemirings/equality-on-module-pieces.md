# Homogeneous submodules agreeing in every degree are equal

Let $A=\bigoplus_{i\in I} A_i$ be a unital semiring internally graded by an additive monoid $I$ with decidable equality. The pieces are additive submonoids, $1\in A_0$, and $A_i A_j\subseteq A_{i+j}$; neither the product in $A$ nor addition in $I$ is required to commute. Let $M=\bigoplus_{j\in J}M_j$ be a left $A$-semimodule internally decomposed into additive submonoids, with decidable equality on $J$. Fix an operation $I\times J\to J$, written $(i,j)\mapsto i+_v j$, for which $A_i M_j\subseteq M_{i+_v j}$. Let $N$ and $P$ be homogeneous $A$-submodules. Suppose that for every $j\in J$ and every $x\in M_j$, $x\in N$ if and only if $x\in P$. Then $N=P$. One need only compare elements lying in individual pieces, not arbitrary mixed sums.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousSubmodule.ext'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Homogeneous/Submodule.lean#L115 "HomogeneousSubmodule.ext'").
