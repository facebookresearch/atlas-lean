# Matrices whose entries lie in a two-sided ideal

Let $R$ be a ring whose multiplication need not be associative or have an identity. Let $S$ be a finite index set and $I$ a two-sided ideal of $R$. Its **entrywise matrix ideal** $M_S(I)$ is the two-sided ideal of the full square matrix ring $M_S(R)$ with underlying set

$$\{B\in M_S(R): B_{ij}\in I\text{ for all }i,j\in S\}.$$

Here a two-sided ideal is an additive subgroup closed under multiplication on either side by arbitrary ring elements. The definition permits an empty index set; in that case there is just one matrix, and it satisfies the entry condition.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TwoSidedIdeal.matrix](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Ideal.lean#L247 "TwoSidedIdeal.matrix").
