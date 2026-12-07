/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp

/-! Whole component evaluation retains native whiskering and coherence Isos. -/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- The full right-whiskered modification Iso evaluates with its actual right component. -/
theorem modIsoApp_whiskerRightIso {F G H : A ⥤ᵖ C} {eta theta : F ⟶ G}
    (X : eta ≅ theta) (tau : G ⟶ H) (a : A) :
    modIsoApp (whiskerRightIso X tau) a = whiskerRightIso (modIsoApp X a) (tau.app a) := by
  apply Iso.ext
  rfl

/-- The entire left-whiskered modification Iso retains both full evaluated values. -/
theorem modIsoApp_whiskerLeftIso {F G H : A ⥤ᵖ C} (tau : F ⟶ G)
    {eta theta : G ⟶ H} (X : eta ≅ theta) (a : A) :
    modIsoApp (whiskerLeftIso tau X) a = whiskerLeftIso (tau.app a) (modIsoApp X a) := by
  apply Iso.ext
  rfl

/-- The whole native associator evaluates to the associator of the original components. -/
theorem modIsoApp_associator {F0 F1 F2 F3 : A ⥤ᵖ C}
    (eta : F0 ⟶ F1) (theta : F1 ⟶ F2) (tau : F2 ⟶ F3) (a : A) :
    modIsoApp (α_ eta theta tau) a = α_ (eta.app a) (theta.app a) (tau.app a) := by
  apply Iso.ext
  rfl

/-- The full native left unitor preserves its original component unitor in both directions. -/
theorem modIsoApp_leftUnitor {F G : A ⥤ᵖ C} (eta : F ⟶ G) (a : A) :
    modIsoApp (λ_ eta) a = λ_ (eta.app a) := by
  apply Iso.ext
  rfl

/-- The complete native right unitor evaluates with its entire original component Iso. -/
theorem modIsoApp_rightUnitor {F G : A ⥤ᵖ C} (eta : F ⟶ G) (a : A) :
    modIsoApp (ρ_ eta) a = ρ_ (eta.app a) := by
  apply Iso.ext
  rfl

section CompositionEvaluationBasics

open Category

universe uX vX wX uY vY wY

variable {X : Type uX} [Bicategory.{wX, vX} X]
  {Y : Type uY} [Bicategory.{wY, vY} Y]

/-- Evaluation retains both whole Isos in their original chronological composite. -/
theorem modIsoApp_trans {F G : X ⥤ᵖ Y} {τ υ ω : F ⟶ G}
    (E : τ ≅ υ) (U : υ ≅ ω) (a : X) :
    modIsoApp (E ≪≫ U) a = modIsoApp E a ≪≫ modIsoApp U a := by
  apply Iso.ext
  rfl


/-- Evaluation preserves the inverse of the same complete modification Iso. -/
theorem modIsoApp_symm {F G : X ⥤ᵖ Y} {τ υ : F ⟶ G}
    (E : τ ≅ υ) (a : X) : modIsoApp E.symm a = (modIsoApp E a).symm := Iso.ext rfl

/-- Evaluation preserves the original complete reflexive modification Iso. -/
theorem modIsoApp_refl {F G : X ⥤ᵖ Y} (τ : F ⟶ G) (a : X) :
    modIsoApp (Iso.refl τ) a = Iso.refl (τ.app a) := Iso.ext rfl

end CompositionEvaluationBasics

end CategoryTheory.Pseudofunctor
