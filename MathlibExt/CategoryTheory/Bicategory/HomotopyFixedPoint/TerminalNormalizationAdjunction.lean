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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The original unit and counit pastings for terminal normalization

Both comparison words use the same original isomorphism M and its inverse.
The unit and counit components are the independently retained right
unitors of the identity. These equations keep all original weak
associators and unitors.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.IdentityLoop.TerminalComponent.AdjunctionCoherence

open Category Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {x : B} {J : x ⟶ x}

/-- Whole original unit naturality, with both M cells and all ambient constraints. -/
theorem unit_naturality (M : J ≅ 𝟙 x) :
    J ◁ (ρ_ (𝟙 x)).inv ≫ (α_ J (𝟙 x) (𝟙 x)).inv ≫
        ((ρ_ J).hom ≫ M.hom ≫ (λ_ (𝟙 x)).inv) ▷ (𝟙 x) ≫
        (α_ (𝟙 x) (𝟙 x) (𝟙 x)).hom ≫
        (𝟙 x) ◁ ((ρ_ (𝟙 x)).hom ≫ M.inv ≫ (λ_ J).inv) ≫
        (α_ (𝟙 x) (𝟙 x) J).inv =
      (ρ_ J).hom ≫ (λ_ J).inv ≫ (ρ_ (𝟙 x)).inv ▷ J := by
  let A := whiskerLeftIso J (ρ_ (𝟙 x)).symm ≪≫
    (α_ J (𝟙 x) (𝟙 x)).symm ≪≫ whiskerRightIso (ρ_ J) (𝟙 x) ≪≫ ρ_ J
  let W := (ρ_ (𝟙 x)).symm ≪≫ whiskerRightIso (λ_ (𝟙 x)).symm (𝟙 x) ≪≫
    α_ (𝟙 x) (𝟙 x) (𝟙 x) ≪≫ whiskerLeftIso (𝟙 x) (ρ_ (𝟙 x)) ≪≫ λ_ (𝟙 x)
  let S := (λ_ J).symm ≪≫ whiskerLeftIso (𝟙 x) (λ_ J).symm ≪≫
    (α_ (𝟙 x) (𝟙 x) J).symm
  have hW : W = Iso.refl (𝟙 x) := by
    apply Iso.ext
    simp only [W, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  calc
    _ = A.hom ≫ M.hom ≫ W.hom ≫ M.inv ≫ S.hom := by
      simp only [A, W, S, Iso.trans_hom, Iso.symm_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom]
      simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
      bicategory
    _ = A.hom ≫ S.hom := by
      rw [hW]
      simp only [Iso.refl_hom, Category.id_comp, Iso.hom_inv_id_assoc]
    _ = _ := by
      simp only [A, S, Iso.trans_hom, Iso.symm_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory

/-- Whole original counit naturality for the independent inverse comparison. -/
theorem counit_naturality (M : J ≅ 𝟙 x) :
    (𝟙 x) ◁ (ρ_ (𝟙 x)).hom ≫
        ((ρ_ (𝟙 x)).hom ≫ (λ_ (𝟙 x)).inv) =
      (α_ (𝟙 x) (𝟙 x) (𝟙 x)).inv ≫
        ((ρ_ (𝟙 x)).hom ≫ M.inv ≫ (λ_ J).inv) ▷ (𝟙 x) ≫
        (α_ (𝟙 x) J (𝟙 x)).hom ≫
        (𝟙 x) ◁ ((ρ_ J).hom ≫ M.hom ≫ (λ_ (𝟙 x)).inv) ≫
        (α_ (𝟙 x) (𝟙 x) (𝟙 x)).inv ≫ (ρ_ (𝟙 x)).hom ▷ (𝟙 x) := by
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  let A := (α_ (𝟙 x) (𝟙 x) (𝟙 x)).symm ≪≫
    whiskerRightIso (ρ_ (𝟙 x)) (𝟙 x) ≪≫ ρ_ (𝟙 x)
  let W := (ρ_ J).symm ≪≫ whiskerRightIso (λ_ J).symm (𝟙 x) ≪≫
    α_ (𝟙 x) J (𝟙 x) ≪≫ whiskerLeftIso (𝟙 x) (ρ_ J) ≪≫ λ_ J
  let S := (λ_ (𝟙 x)).symm ≪≫ whiskerLeftIso (𝟙 x) (λ_ (𝟙 x)).symm ≪≫
    (α_ (𝟙 x) (𝟙 x) (𝟙 x)).symm ≪≫ whiskerRightIso (ρ_ (𝟙 x)) (𝟙 x)
  have hW : W = Iso.refl J := by
    apply Iso.ext
    simp only [W, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  symm
  calc
    _ = A.hom ≫ M.inv ≫ W.hom ≫ M.hom ≫ S.hom := by
      simp only [A, W, S, Iso.trans_hom, Iso.symm_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory
    _ = A.hom ≫ S.hom := by
      rw [hW]
      simp only [Iso.refl_hom, Category.id_comp, Iso.inv_hom_id_assoc]
    _ = _ := by
      simp only [A, S, Iso.trans_hom, Iso.symm_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory

/-- The original two caps satisfy the actual full first triangle. -/
theorem identity_triangle :
    (ρ_ (𝟙 x)).inv ▷ (𝟙 x) ≫ (α_ (𝟙 x) (𝟙 x) (𝟙 x)).hom ≫
        (𝟙 x) ◁ (ρ_ (𝟙 x)).hom =
      (λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv := by
  bicategory

/-- The same counit equation with the native composite naturality grouped as one cell. -/
theorem counit_naturality_grouped (M : J ≅ 𝟙 x) :
    (𝟙 x) ◁ (ρ_ (𝟙 x)).hom ≫
        ((ρ_ (𝟙 x)).hom ≫ (λ_ (𝟙 x)).inv) =
      ((α_ (𝟙 x) (𝟙 x) (𝟙 x)).inv ≫
        ((ρ_ (𝟙 x)).hom ≫ M.inv ≫ (λ_ J).inv) ▷ (𝟙 x) ≫
        (α_ (𝟙 x) J (𝟙 x)).hom ≫
        (𝟙 x) ◁ ((ρ_ J).hom ≫ M.hom ≫ (λ_ (𝟙 x)).inv) ≫
        (α_ (𝟙 x) (𝟙 x) (𝟙 x)).inv) ≫ (ρ_ (𝟙 x)).hom ▷ (𝟙 x) := by
  simpa only [Category.assoc] using counit_naturality M

/-- Point evaluation retains the identity pad in the original canonical coherence bridge. -/
theorem identity_triangle_padded :
    (ρ_ (𝟙 x)).inv ▷ (𝟙 x) ≫
        ((α_ (𝟙 x) (𝟙 x) (𝟙 x)).hom ≫
          𝟙 (𝟙 x) ▷ ((𝟙 x) ≫ (𝟙 x))) ≫
        (𝟙 x) ◁ (ρ_ (𝟙 x)).hom =
      (λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv := by
  simpa only [Bicategory.id_whiskerRight, Category.assoc, Category.id_comp] using
    (identity_triangle (x := x))

end CategoryTheory.Bicategory.IdentityLoop.TerminalComponent.AdjunctionCoherence
