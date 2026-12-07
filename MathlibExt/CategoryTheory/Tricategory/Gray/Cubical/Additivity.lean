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

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical

/-!
# Native Iso forms of cubical additivity

The two given interchanger equations retain the original strict axis
composition comparisons at both endpoints.
-/

@[expose] public section

namespace CategoryTheory.Gray.CubicalData

open Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]
  {obj : A → B → C} (F : CubicalData A B C obj)

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- The complete given first-axis additivity equation as a native Iso paste. -/
theorem gamma_comp_left_expansion {a₀ a₁ a₂ : A} {b₀ b₁ : B}
    (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (h : b₀ ⟶ b₁) (hF : IsCubical F) :
    F.γ (f ≫ g) h =
      eqToIso (congrArg (fun m => (F.right a₀).map h ≫ m)
        (StrictFunctor.map_comp (F.left b₁) f g)) ≪≫
        (α_ ((F.right a₀).map h) ((F.left b₁).map f) ((F.left b₁).map g)).symm ≪≫
          whiskerRightIso (F.γ f h) ((F.left b₁).map g) ≪≫
            α_ ((F.left b₀).map f) ((F.right a₁).map h) ((F.left b₁).map g) ≪≫
              whiskerLeftIso ((F.left b₀).map f) (F.γ g h) ≪≫
                (α_ ((F.left b₀).map f) ((F.left b₀).map g) ((F.right a₂).map h)).symm ≪≫
                  (eqToIso (congrArg (fun m => m ≫ (F.right a₂).map h)
                    (StrictFunctor.map_comp (F.left b₀) f g))).symm := by
  apply Iso.ext
  rw [hF.γ_comp_left f g h]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_trans, eqToHom_trans_assoc]

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- The complete given second-axis additivity equation as a native Iso paste. -/
theorem gamma_comp_right_expansion {a₀ a₁ : A} {b₀ b₁ b₂ : B}
    (f : a₀ ⟶ a₁) (g : b₀ ⟶ b₁) (h : b₁ ⟶ b₂) (hF : IsCubical F) :
    F.γ f (g ≫ h) =
      eqToIso (congrArg (fun m => m ≫ (F.left b₂).map f)
        (StrictFunctor.map_comp (F.right a₀) g h)) ≪≫
        α_ ((F.right a₀).map g) ((F.right a₀).map h) ((F.left b₂).map f) ≪≫
          whiskerLeftIso ((F.right a₀).map g) (F.γ f h) ≪≫
            (α_ ((F.right a₀).map g) ((F.left b₁).map f) ((F.right a₁).map h)).symm ≪≫
              whiskerRightIso (F.γ f g) ((F.right a₁).map h) ≪≫
                α_ ((F.left b₀).map f) ((F.right a₁).map g) ((F.right a₁).map h) ≪≫
                  (eqToIso (congrArg (fun m => (F.left b₀).map f ≫ m)
                    (StrictFunctor.map_comp (F.right a₁) g h))).symm := by
  apply Iso.ext
  rw [hF.γ_comp_right f g h]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_trans, eqToHom_trans_assoc]

end CategoryTheory.Gray.CubicalData
