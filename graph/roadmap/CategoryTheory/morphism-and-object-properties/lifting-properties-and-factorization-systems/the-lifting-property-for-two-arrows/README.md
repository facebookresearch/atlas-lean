# The lifting property for two arrows

Let $i:A\to B$ and $p:X\to Y$ be arrows in a category. The pair has the lifting property if for every $u:A\to X$ and $v:B\to Y$ with $p\circ u=v\circ i$, there is an arrow $d:B\to X$ satisfying both $d\circ i=u$ and $p\circ d=v$.

## Idea

The square makes the two routes from $A$ to $Y$ agree. A lift fills in the missing diagonal so that both smaller triangles commute; the diagonal need not be unique.

## Statements

- [A diagonal in every commutative square](definition.md) (`CategoryTheory.HasLiftingProperty`)

## In Mathlib

- [Transfer a lifting problem across an adjunction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/LiftingProperties/Adjunction.lean#L93 "CategoryTheory.Adjunction.hasLiftingProperty_iff")
- [Pushout of the left arrow preserves its lifting property](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/LiftingProperties/Limits.lean#L29 "CategoryTheory.IsPushout.hasLiftingProperty")
- [Pass a lifting property to arrows in a slice category](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/LiftingProperties/Over.lean#L48 "CategoryTheory.HasLiftingProperty.over")
- [Collect the arrows lifting on the left against every arrow in a chosen class](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/LiftingProperty.lean#L34 "CategoryTheory.MorphismProperty.llp")
