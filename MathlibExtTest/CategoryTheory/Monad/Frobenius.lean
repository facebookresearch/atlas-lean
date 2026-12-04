/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.Frobenius
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.Int.TypeTags

open CategoryTheory

namespace FrobeniusMonadTests

noncomputable section

universe v v₂ u u₂

variable {C : Type u} [Category.{v} C]

private def scaledIdentity (α : 𝟭 C ≅ 𝟭 C) : FrobeniusMonad C where
  toMonad := Monad.id C
  ε := α.inv
  δ := α.hom
  coassoc X := by rfl
  left_counit X := α.hom_inv_id_app X
  right_counit X := α.hom_inv_id_app X
  frobenius_left X := by simp [Monad.id]
  frobenius_right X := by simp [Monad.id]

private theorem scaledIdentity_window (α : 𝟭 C ≅ 𝟭 C) :
    (scaledIdentity α).window = α.hom := by
  ext X
  change α.hom.app X ≫ 𝟙 X = α.hom.app X
  exact Category.comp_id _

private def shift : 𝟭 (SingleObj (Multiplicative ℤ)) ≅ 𝟭 (SingleObj (Multiplicative ℤ)) :=
  NatIso.ofComponents (fun X ↦
    { hom := Multiplicative.ofAdd 1
      inv := Multiplicative.ofAdd (-1)
      hom_inv_id := rfl
      inv_hom_id := rfl }) (by
        intro X Y f
        let f₀ : Multiplicative ℤ := f
        change (Multiplicative.ofAdd 1 : Multiplicative ℤ) * f₀ =
          f₀ * Multiplicative.ofAdd 1
        exact mul_comm _ _)

-- This window is an actual nonidentity automorphism, rather than the special case.
example : (scaledIdentity shift).window ≠ 𝟙 _ := by
  intro h
  rw [scaledIdentity_window] at h
  have h := congrArg (fun α ↦ Multiplicative.toAdd (α.app (SingleObj.star _))) h
  change (1 : ℤ) = 0 at h
  cases h

private instance scaledIdentity_window_isIso (α : 𝟭 C ≅ 𝟭 C) :
    IsIso (scaledIdentity α).window := by
  rw [scaledIdentity_window]
  exact α.isIso_hom

example (α : 𝟭 C ≅ 𝟭 C) :
    (scaledIdentity α).normalizedFrobeniusMonad.Special :=
  (scaledIdentity α).normalizedFrobeniusMonadSpecial

private abbrev shiftFrobenius : FrobeniusMonad (SingleObj (Multiplicative ℤ)) :=
  scaledIdentity shift

private abbrev shiftSeparable : shiftFrobenius.toMonad.Separable :=
  shiftFrobenius.separableOfWindowIsIso

private abbrev shiftCoseparable : shiftFrobenius.toComonad.Coseparable :=
  shiftFrobenius.coseparableOfWindowIsIso

private abbrev shiftFreeAlgebra : shiftFrobenius.toMonad.Algebra :=
  shiftFrobenius.toMonad.free.obj (SingleObj.star (Multiplicative ℤ))

private abbrev shiftCofreeCoalgebra : shiftFrobenius.toComonad.Coalgebra :=
  shiftFrobenius.toComonad.cofree.obj (SingleObj.star (Multiplicative ℤ))

-- The nonidentity window supplies the splitting used by the natural free projector.
example : shiftSeparable.algebraProjectorNatTrans.app shiftFreeAlgebra =
    shiftSeparable.algebraProjector shiftFreeAlgebra :=
  shiftSeparable.algebraProjectorNatTrans_app shiftFreeAlgebra

example : shiftSeparable.algebraProjector shiftFreeAlgebra ≫
    shiftSeparable.algebraProjector shiftFreeAlgebra =
      shiftSeparable.algebraProjector shiftFreeAlgebra :=
  shiftSeparable.algebraProjector_idempotent shiftFreeAlgebra

example : shiftSeparable.algebraProjectorNatTrans ≫
    shiftSeparable.algebraProjectorNatTrans = shiftSeparable.algebraProjectorNatTrans :=
  shiftSeparable.algebraProjectorNatTrans_idempotent

-- Its coseparability splitting supplies the dual cofree projector.
example : shiftCoseparable.coalgebraProjectorNatTrans.app shiftCofreeCoalgebra =
    shiftCoseparable.coalgebraProjector shiftCofreeCoalgebra :=
  shiftCoseparable.coalgebraProjectorNatTrans_app shiftCofreeCoalgebra

example : shiftCoseparable.coalgebraProjector shiftCofreeCoalgebra ≫
    shiftCoseparable.coalgebraProjector shiftCofreeCoalgebra =
      shiftCoseparable.coalgebraProjector shiftCofreeCoalgebra :=
  shiftCoseparable.coalgebraProjector_idempotent shiftCofreeCoalgebra

example : shiftCoseparable.coalgebraProjectorNatTrans ≫
    shiftCoseparable.coalgebraProjectorNatTrans = shiftCoseparable.coalgebraProjectorNatTrans :=
  shiftCoseparable.coalgebraProjectorNatTrans_idempotent

-- The retract maps and their naturality need an arbitrary separable monad only.
example {T : Monad C} (S : T.Separable) (A : T.Algebra) :
    SplitEpi (T.adj.counit.app A) := S.algebraActionSplitEpi A

example {T : Monad C} (S : T.Separable) :
    S.algebraSectionNatTrans ≫ T.adj.counit = 𝟙 _ :=
  S.algebraSectionNatTrans_action

example {G : Comonad C} (S : G.Coseparable) (A : G.Coalgebra) :
    SplitMono (G.adj.unit.app A) := S.coalgebraCoactionSplitMono A

example {G : Comonad C} (S : G.Coseparable) :
    G.adj.unit ≫ S.coalgebraRetractionNatTrans = 𝟙 _ :=
  S.coalgebraCoactionNatTrans_retraction

-- A preserved full subcategory inherits the same algebraic splitting construction.
example (F : FrobeniusMonad C) (P : ObjectProperty C)
    (hP : ∀ X, P X → P (F.obj X)) (S : F.Special)
    (A : (F.restrictTo P hP).toMonad.Algebra) :
    SplitEpi ((F.restrictTo P hP).toMonad.adj.counit.app A) :=
  (S.restrictTo P hP).separable.algebraActionSplitEpi A

-- A negative Laurent window undoes one handle attachment.
example (F : FrobeniusMonad C) [IsIso F.window] (X : C) :
    (F.windowZPower (-1)).asIso.hom.app X ≫ F.window.app X = 𝟙 (F.obj X) := by
  change (F.windowZPower (Int.negSucc 0)).asIso.hom.app X ≫ F.window.app X = _
  rw [F.windowZPower_negSucc_hom_app]
  simpa only [Nat.zero_add, pow_one, FrobeniusMonad.windowAut, asIso_hom] using
    (asIso F.window).inv_hom_id_app X

-- Construction from an ambidextrous adjunction keeps all four universes independent.
example {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C}
    (h : L ⊣ R) (k : R ⊣ L) (X : C) :
    (FrobeniusMonad.ofAmbiadjunction h k).μ.app X ≫
        (FrobeniusMonad.ofAmbiadjunction h k).δ.app X =
      (FrobeniusMonad.ofAmbiadjunction h k).δ.app ((L ⋙ R).obj X) ≫
        (L ⋙ R).map ((FrobeniusMonad.ofAmbiadjunction h k).μ.app X) :=
  (FrobeniusMonad.ofAmbiadjunction h k).frobenius_left X

end

end FrobeniusMonadTests
