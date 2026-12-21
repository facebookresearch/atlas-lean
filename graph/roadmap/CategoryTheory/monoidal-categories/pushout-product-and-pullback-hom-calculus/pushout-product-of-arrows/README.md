# Pushout product of arrows

For maps $f:A\to B$ and $g:X\to Y$ in a monoidal category with pushouts, their pushout product is the map $(B\otimes X)\amalg_{A\otimes X}(A\otimes Y)\to B\otimes Y$ induced by tensoring $g$ on the left with $B$ and $f$ on the right with $Y$. This construction is functorial in both arrows.

## Idea

The tensor square has four corners. The pushout first combines the two adjacent sides on which only one input has advanced; the comparison to the fourth corner advances both.

## Statements

- [Pushout product of arrows](statement.md) (`CategoryTheory.MonoidalCategory.Arrow.pushoutProduct`)

## In Mathlib

- Exchange of the two pushout inputs using the tensor braiding: [`CategoryTheory.Functor.PushoutObjObj.flipTensor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Braided/PushoutObjObj.lean#L35 "CategoryTheory.Functor.PushoutObjObj.flipTensor").
- [The arrow category carries the pushout-product tensor for a braided cartesian closed category with pushouts and an initial object](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Arrow.lean#L118 "CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.instArrow").
