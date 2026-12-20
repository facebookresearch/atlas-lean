# Base change of a graded algebra

Let $R,S$ be commutative semirings with $S$ an $R$-algebra, and let $A$ be a semiring algebra over $R$. Suppose $R$-submodules $A_i$, indexed by an additive monoid with decidable equality, give an internal grading: every element has a unique finitely supported family of homogeneous components summing to it, $1\in A_0$, and $ab\in A_{i+j}$ for $a\in A_i$, $b\in A_j$. Then $S\otimes_R A$ is internally graded as an $S$-algebra. Its degree-$i$ component is the $S$-span of the tensors $1\otimes a$ with $a\in A_i$. No flatness assumption on $S$ is needed.

Source: Mathlib, [GradedAlgebra.baseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/TensorProduct.lean#L37 "GradedAlgebra.baseChange").
