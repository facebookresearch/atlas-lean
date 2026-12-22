# Additive group seminorms

On an additive group $G$, a real-valued group seminorm is a function $p:G\to\mathbb R$ satisfying the following identities and inequality for all $x,y\in G$: $p(0)=0$, $p(x+y)≤p(x)+p(y)$ and $p(-x)=p(x)$.

## Idea

Subadditivity applied to $x+(-x)$ implies nonnegativity. A nonzero element can nevertheless have seminorm zero.

## Statements

- [Subadditivity and invariance under negation](subadditivity-and-invariance-under-negation.md) (`AddGroupSeminorm`)

## In Mathlib

- [A class of maps satisfying the additive group seminorm laws](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Hom/GroupNorm.lean#L48 "AddGroupSeminormClass") (`Algebra/Order/Hom/GroupNorm`)
- [Inducing a seminormed group from a chosen seminorm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Order/Hom/Basic.lean#L32 "GroupSeminormClass.toSeminormedGroup") (`Analysis/Normed/Order/Hom/Basic`)
