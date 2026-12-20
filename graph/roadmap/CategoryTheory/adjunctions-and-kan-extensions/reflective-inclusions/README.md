# Reflective inclusions

For R:D → C, a reflective structure consists of fullness and faithfulness of R, a functor L:C → D and adjunction data L ⊣ R.

## Idea

Reflection gives the best approximation by an object of the smaller category in the direction of maps out of the original object. Full faithfulness keeps all morphisms between objects already in the subcategory.

## Statements

- [Reflective inclusions](statement.md) — `CategoryTheory.Reflective`.

## In Mathlib

- [Invertibility of the counit for a fully faithful right adjoint — `CategoryTheory.Adjunction.counit_isIso_of_R_fully_faithful`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/FullyFaithful.lean#L92 "CategoryTheory.Adjunction.counit_isIso_of_R_fully_faithful")
- [Colimit preservation under a fully faithful adjunction — `CategoryTheory.Adjunction.preservesColimitsOfShape_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/FullyFaithfulLimits.lean#L38 "CategoryTheory.Adjunction.preservesColimitsOfShape_iff")
