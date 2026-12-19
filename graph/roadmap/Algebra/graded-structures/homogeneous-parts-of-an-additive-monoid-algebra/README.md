# Homogeneous parts of an additive monoid algebra

Let $R$ be a commutative semiring, $M$ and $I$ arbitrary types, and $f:M\to I$ any function. For $i$ in $I$, the degree-$i$ submodule consists of finitely supported $R$-valued sums on $M$ for which every label $m$ with nonzero coefficient satisfies $f(m)=i$. Neither type needs an addition, and no additivity of $f$ is assumed. This defines the individual submodules, not a multiplication law for a grading.

## Idea

When the degree map is the identity on $M$, the part of degree $m$ consists of the multiples of the single basis element labelled by $m$. For a general degree map, several labels can have the same degree: a homogeneous sum can then use any of those labels.

## Statements

- [Homogeneous parts of an additive monoid algebra — definition](statement.md) (`AddMonoidAlgebra.gradeBy`)

## In Mathlib

- [For the identity degree map, the homogeneous part is the range of the single-coordinate linear map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Grading.lean#L73 "AddMonoidAlgebra.grade_eq_lsingle_range")
