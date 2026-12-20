# Base change of a graded algebra

Let $R,S$ be commutative semirings with $S$ an $R$-algebra, and let $A$ be a semiring algebra over $R$. Suppose $R$-submodules $A_i$, indexed by an additive monoid with decidable equality, give an internal grading: every element has a unique finitely supported family of homogeneous components summing to it, $1\in A_0$, and $ab\in A_{i+j}$ for $a\in A_i$, $b\in A_j$. Then $S\otimes_R A$ is internally graded as an $S$-algebra. Its degree-$i$ component is the $S$-span of the tensors $1\otimes a$ with $a\in A_i$. No flatness assumption on $S$ is needed.

## Idea

A tensor $s\otimes a$ with $a\in A_i$ lands in the degree-$i$ component, but it may be zero. For example, after extending scalars from $\mathbb Z$ to $\mathbb F_2$, the nonzero degree-one element $2t$ of $\mathbb Z[t]$ maps to zero.

## Statements

- [Base change of a graded algebra](statement.md) (`GradedAlgebra.baseChange`)
