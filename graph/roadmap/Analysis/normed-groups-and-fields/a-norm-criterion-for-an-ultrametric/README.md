# A norm criterion for an ultrametric

Let $G$ be a group with seminorm $\|\cdot\|$ and its induced pseudodistance $d$. If $\|xy\|\le\max(\|x\|,\|y\|)$ for all $x,y\in G$, then $d(x,z)\le\max(d(x,y),d(y,z))$ for all $x,y,z\in G$. The strong triangle inequality does not require distinct points to have positive distance.

## Idea

Factor the group difference from $x$ to $z$ through $y$. The maximum bound on the product becomes the strong triangle inequality for distances.

## Statements

- [The strong norm inequality gives an ultrametric distance](the-strong-norm-inequality-gives-an-ultrametric.md) (`IsUltrametricDist.isUltrametricDist_of_forall_norm_mul_le_max_norm`)

## In Mathlib

- [Recovering an additive triangle inequality from a maximum bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/IsNonarchimedean.lean#L26 "IsNonarchimedean.add_le") (`Algebra/Order/Ring/IsNonarchimedean`)
- [Transferring ultrametricity through a normed algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/Ultra.lean#L41 "IsUltrametricDist.of_normedAlgebra") (`Analysis/Normed/Algebra/Ultra`)
- [An ultrametric norm test based on adding one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Field/Ultra.lean#L45 "IsUltrametricDist.isUltrametricDist_of_forall_norm_add_one_le_max_norm_one") (`Analysis/Normed/Field/Ultra`)
- [The ultrametric distance induced by a nonarchimedean seminorm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Order/Hom/Ultra.lean#L34 "AddGroupSeminormClass.isUltrametricDist") (`Analysis/Normed/Order/Hom/Ultra`)
- [Bounding the norm of one plus an element](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Ring/Ultra.lean#L53 "IsUltrametricDist.norm_add_one_le_max_norm_one") (`Analysis/Normed/Ring/Ultra`)
