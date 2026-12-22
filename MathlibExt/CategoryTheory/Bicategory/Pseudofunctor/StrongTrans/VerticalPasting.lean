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

public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Left
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Whole vertical-composition naturality as its given binary paste

The complete naturality Iso of vertical composition is the existing
two-factor naturality paste. Both supplied squares and their selected
inverse directions are retained.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B] {F G H : A ⥤ᵖ B}

/-- Vertical composition retains the entire binary naturality paste. -/
theorem vcomp_naturality_iso (eta : F ⟶ G) (theta : G ⟶ H)
    {a b : A} (f : a ⟶ b) :
    (eta ≫ theta).naturality f =
      twoFactorNaturalityIso (eta.naturality f) (theta.naturality f) := by
  apply Iso.ext
  rfl

universe wC vC uC

/-- The same binary paste reads prewhiskering at the actual mapped source arrow. -/
theorem vcomp_pfWhiskerLeft_naturality_hom
    {C : Type uC} [Bicategory.{wC, vC} C] (K : A ⥤ᵖ B)
    {P Q : B ⥤ᵖ C} {R : A ⥤ᵖ C} (tau : R ⟶ K.comp P) (eta : P ⟶ Q)
    {a b : A} (f : a ⟶ b) :
    ((tau ≫ Pseudofunctor.pfWhiskerLeft K eta).naturality f).hom =
      (twoFactorNaturalityIso (tau.naturality f) (eta.naturality (K.map f))).hom :=
  congrArg Iso.hom (vcomp_naturality_iso tau (Pseudofunctor.pfWhiskerLeft K eta) f)

end CategoryTheory.Pseudofunctor.StrongTrans
