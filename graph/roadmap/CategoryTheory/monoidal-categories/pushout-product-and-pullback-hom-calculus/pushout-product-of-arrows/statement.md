# Pushout product of arrows

For maps $f:A\to B$ and $g:X\to Y$ in a monoidal category with pushouts, their pushout product is the map $(B\otimes X)\amalg_{A\otimes X}(A\otimes Y)\to B\otimes Y$ induced by tensoring $g$ on the left with $B$ and $f$ on the right with $Y$. This construction is functorial in both arrows.

Source: Mathlib, [`CategoryTheory.MonoidalCategory.Arrow.pushoutProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/PushoutProduct.lean#L70 "CategoryTheory.MonoidalCategory.Arrow.pushoutProduct").
