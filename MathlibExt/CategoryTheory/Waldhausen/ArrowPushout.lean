/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Waldhausen.CofibrationArrow
import Mathlib.CategoryTheory.Limits.Comma

/-!
# Pointwise pushouts in the Waldhausen arrow category

A pointwise cofibration of arrows and an arbitrary square determine selected
component pushouts, an induced arrow between their apices, and a literal
pushout in `Arrow C`.  The cobase leg is retained as a pointwise cofibration.

This file installs no pushout or Waldhausen instance and makes no relative
cofibration, cylinder, Stage, or Approximation claim.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits

universe v u

namespace CategoryTheory.Waldhausen

variable (C : Type u) [Category.{v} C] [HasZeroObject C]
  [WaldhausenCategoryWithoutGluing C]

/-- A selected pointwise pushout presentation of two morphisms in `Arrow C`.
The cobase leg `inl` starts at `Z`; `inr` starts at `Y`. -/
structure ArrowPushoutPresentation {X Y Z : Arrow C}
    (i : X ⟶ Y) (g : X ⟶ Z) where
  apex : Arrow C
  inl : Z ⟶ apex
  inr : Y ⟶ apex
  isPushout_left : IsPushout g.left i.left inl.left inr.left
  isPushout_right : IsPushout g.right i.right inl.right inr.right
  inl_cofibration : arrowCofibrations C inl

namespace ArrowPushoutPresentation

variable {C}
variable {X Y Z : Arrow C} (i : X ⟶ Y) (g : X ⟶ Z)

/-- Select a pointwise arrow pushout from the local Waldhausen pushout
axioms. -/
noncomputable def ofPointwiseCofibration
    (hi : arrowCofibrations C i) :
    ArrowPushoutPresentation C i g := by
  have h : Nonempty (ArrowPushoutPresentation C i g) := by
    obtain ⟨PL, inlZL, inrYL, hPL, hinlZL⟩ :=
      WaldhausenCategoryWithoutGluing.cofibration_pushout (C := C)
        i.left hi.1 Z.left g.left
    obtain ⟨PR, inlZR, inrYR, hPR, hinlZR⟩ :=
      WaldhausenCategoryWithoutGluing.cofibration_pushout (C := C)
        i.right hi.2 Z.right g.right
    have hagree :
        g.left ≫ (Z.hom ≫ inlZR) =
          i.left ≫ (Y.hom ≫ inrYR) := by
      calc
        g.left ≫ (Z.hom ≫ inlZR) =
            (g.left ≫ Z.hom) ≫ inlZR :=
          (Category.assoc _ _ _).symm
        _ = (X.hom ≫ g.right) ≫ inlZR := by rw [g.w]
        _ = X.hom ≫ (g.right ≫ inlZR) :=
          Category.assoc _ _ _
        _ = X.hom ≫ (i.right ≫ inrYR) := by rw [hPR.w]
        _ = (X.hom ≫ i.right) ≫ inrYR :=
          (Category.assoc _ _ _).symm
        _ = (i.left ≫ Y.hom) ≫ inrYR := by rw [i.w]
        _ = i.left ≫ (Y.hom ≫ inrYR) :=
          Category.assoc _ _ _
    let apexHom : PL ⟶ PR :=
      hPL.desc (Z.hom ≫ inlZR) (Y.hom ≫ inrYR) hagree
    let apex : Arrow C := Arrow.mk apexHom
    let inl : Z ⟶ apex := Arrow.homMk inlZL inlZR (by
      dsimp only [apex, apexHom]
      exact hPL.inl_desc _ _ _)
    let inr : Y ⟶ apex := Arrow.homMk inrYL inrYR (by
      dsimp only [apex, apexHom]
      exact hPL.inr_desc _ _ _)
    exact ⟨{
      apex := apex
      inl := inl
      inr := inr
      isPushout_left := hPL
      isPushout_right := hPR
      inl_cofibration := ⟨hinlZL, hinlZR⟩ }⟩
  exact Classical.choice h

/-- The selected component pushouts satisfy the literal pushout universal
property in `Arrow C`. -/
theorem isPushout (P : ArrowPushoutPresentation C i g) :
    IsPushout g i P.inl P.inr := by
  have w : g ≫ P.inl = i ≫ P.inr :=
    Arrow.hom_ext _ _ P.isPushout_left.w P.isPushout_right.w
  exact IsPushout.of_isColimit
    (Comma.fstSndJointlyReflectColimit (L := 𝟭 C) (R := 𝟭 C)
      ((isColimitMapCoconePushoutCoconeEquiv (Comma.fst (𝟭 C) (𝟭 C)) w).symm
        P.isPushout_left.isColimit)
      ((isColimitMapCoconePushoutCoconeEquiv (Comma.snd (𝟭 C) (𝟭 C)) w).symm
        P.isPushout_right.isColimit))

end ArrowPushoutPresentation

end CategoryTheory.Waldhausen

end
