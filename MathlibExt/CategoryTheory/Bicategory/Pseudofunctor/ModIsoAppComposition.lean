/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoAppPasting
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering

/-! # Whole modification Iso evaluation under the actual composition operations -/

@[expose] public section

noncomputable section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe uX vX wX uY vY wY uZ vZ wZ

variable {X : Type uX} [Bicategory.{wX, vX} X]
  {Y : Type uY} [Bicategory.{wY, vY} Y]
  {Z : Type uZ} [Bicategory.{wZ, vZ} Z]

/-- The complete original post-whiskering compositor evaluates to its actual local mapComp. -/
theorem modIsoApp_pfWhiskerRightVcomp {F G H : X ⥤ᵖ Y}
    (τ : F ⟶ G) (υ : G ⟶ H) (P : Y ⥤ᵖ Z) (a : X) :
    modIsoApp (pfWhiskerRightVcomp τ υ P) a = P.mapComp (τ.app a) (υ.app a) := Iso.ext rfl

/-- Evaluation retains the exact original whole equality Iso. -/
theorem modIsoApp_eqToIso {F G : X ⥤ᵖ Y} {τ υ : F ⟶ G} (h : τ = υ) (a : X) :
    modIsoApp (eqToIso h) a = eqToIso (congrArg (fun ξ => ξ.app a) h) := by
  cases h
  rfl

/-- Actual postcomposition evaluates the whole original Iso through the same local map functor. -/
theorem modIsoApp_pfWhiskerRight {F G : X ⥤ᵖ Y}
    (P : Y ⥤ᵖ Z) {τ υ : F ⟶ G} (E : τ ≅ υ) (a : X) :
    modIsoApp (pfWhiskerRightIso P E) a = P.map₂Iso (modIsoApp E a) := by
  apply Iso.ext
  rfl

/-- Both complete modifications and both original boundary Isos retain their entire paste. -/
theorem modIsoApp_trans_pasting {F G : X ⥤ᵖ Y} {τ υ ω : F ⟶ G}
    (E : τ ≅ υ) (U : υ ≅ ω) (a : X) {p q : F.obj a ⟶ G.obj a}
    (A : p ≅ τ.app a) (B : ω.app a ≅ q) :
    A ≪≫ modIsoApp (E ≪≫ U) a ≪≫ B =
      A ≪≫ modIsoApp E a ≪≫ modIsoApp U a ≪≫ B :=
  (congrArg (fun I => A ≪≫ I ≪≫ B) (modIsoApp_trans E U a)).trans
    (congrArg (fun I => A ≪≫ I) (Iso.trans_assoc (modIsoApp E a) (modIsoApp U a) B))

end CategoryTheory.Pseudofunctor
