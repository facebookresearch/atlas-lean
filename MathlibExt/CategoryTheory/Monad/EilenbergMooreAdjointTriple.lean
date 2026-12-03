/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
public import Mathlib.CategoryTheory.Adjunction.Triple

/-!
# Adjoint triples lifted to Eilenberg--Moore categories

For monads `T` on `C` and `S` on `D`, an adjoint triple `L ⊣ M ⊣ R` lifts to their
algebra categories when all three functors have monad comparisons and the two
units and counits are compatible with those comparisons. The algebra adjunctions are
constructed from these equations. The two carrier categories have independent universes.

Adapted from `SyntheticGeometry/CategoryTheory/Monad/EilenbergMooreAdjointTriple.lean`.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Monad

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- Primitive compatibility data for lifting an adjoint triple between monadic categories. -/
structure EMAdjointTriple (T : Monad C) (S : Monad D)
    (L : C ⥤ D) (M : D ⥤ C) (R : C ⥤ D) where
  /-- The left carrier adjunction. -/
  leftAdjunction : L ⊣ M
  /-- The right carrier adjunction. -/
  rightAdjunction : M ⊣ R
  /-- Monad comparison for the left functor. -/
  leftComparison : EMBaseChange T S L
  /-- Monad comparison for the middle functor. -/
  middleComparison : EMBaseChange S T M
  /-- Monad comparison for the right functor. -/
  rightComparison : EMBaseChange T S R
  /-- Compatibility of the left unit. -/
  leftUnitCompatibility : ∀ X,
    T.map (leftAdjunction.unit.app X) ≫
        (leftComparison.comp
          middleComparison).comparison.app X =
      (EMBaseChange.id T).comparison.app X ≫ leftAdjunction.unit.app (T.obj X)
  /-- Compatibility of the left counit. -/
  leftCounitCompatibility : ∀ X,
    S.map (leftAdjunction.counit.app X) ≫ (EMBaseChange.id S).comparison.app X =
      (middleComparison.comp
        leftComparison).comparison.app X ≫
          leftAdjunction.counit.app (S.obj X)
  /-- Compatibility of the right unit. -/
  rightUnitCompatibility : ∀ X,
    S.map (rightAdjunction.unit.app X) ≫
        (middleComparison.comp
          rightComparison).comparison.app X =
      (EMBaseChange.id S).comparison.app X ≫ rightAdjunction.unit.app (S.obj X)
  /-- Compatibility of the right counit. -/
  rightCounitCompatibility : ∀ X,
    T.map (rightAdjunction.counit.app X) ≫ (EMBaseChange.id T).comparison.app X =
      (rightComparison.comp
        middleComparison).comparison.app X ≫
          rightAdjunction.counit.app (T.obj X)

namespace EMAdjointTriple

variable {T : Monad C} {S : Monad D} {L : C ⥤ D} {M : D ⥤ C} {R : C ⥤ D}

/-- The adjoint triple on algebra categories obtained by lifting both carrier adjunctions. -/
def lift (A : EMAdjointTriple T S L M R) : Adjunction.Triple
    A.leftComparison.lift A.middleComparison.lift A.rightComparison.lift where
  adj₁ := EMBaseChange.liftAdjunction
    A.leftComparison A.middleComparison
    A.leftAdjunction A.leftUnitCompatibility A.leftCounitCompatibility
  adj₂ := EMBaseChange.liftAdjunction
    A.middleComparison A.rightComparison
    A.rightAdjunction A.rightUnitCompatibility A.rightCounitCompatibility

end EMAdjointTriple

end CategoryTheory.Monad
