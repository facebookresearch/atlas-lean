# Presentability at a regular cardinal

Fix a regular cardinal $\kappa$ in a size universe. An object $X$ of a category $C$ is $\kappa$-presentable if the functor $\operatorname{Hom}(X,-)$ preserves colimits indexed by small $\kappa$-filtered categories in that universe. This tests colimits that exist; it does not require all such colimits to exist in $C$.

## Idea

For sets, a map out of a small collection of generators can already be seen at a sufficiently late stage. The hom-functor formulation makes the test meaningful without referring to elements of an arbitrary object.

## Statements

- [Presentability at a regular cardinal: definition](statement.md) (`CategoryTheory.IsCardinalPresentable`)

## In Mathlib

- [Finitely presentable objects (`IsFinitelyPresentable`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/Finite.lean#L48 "CategoryTheory.IsFinitelyPresentable")
- [Presentability in the category of sets (`isCardinalPresentable_iff`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/Type.lean#L125 "CategoryTheory.Types.isCardinalPresentable_iff")
- [Presentability of objects carried by a left adjoint (`isCardinalPresentable_leftAdjoint_obj`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/Adjunction.lean#L41 "CategoryTheory.Adjunction.isCardinalPresentable_leftAdjoint_obj")
- [Presentability passes to retracts (`isCardinalPresentable`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/Retracts.lean#L24 "CategoryTheory.Retract.isCardinalPresentable")
- [Presentability in a discrete category (`isCardinalPresentable`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/IsDiscrete.lean#L30 "CategoryTheory.IsDiscrete.isCardinalPresentable")
- [Colimits of κ-presentables indexed by a category with fewer than κ arrows](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/Limits.lean#L165 "CategoryTheory.isCardinalPresentable_of_isColimit'")
