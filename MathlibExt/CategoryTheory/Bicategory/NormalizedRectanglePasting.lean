/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.AssociativeUnitActions.Coherence
import MathlibExt.CategoryTheory.Bicategory.NormalizedRectangleUnitCaps

/-! # Cancel four identity side maps from a full bicategorical rectangle -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w uJ vJ

open CategoryTheory Bicategory
open scoped Bicategory

namespace CategoryTheory.Bicategory.NormalizedRectangle

open AssociativeUnitActions

variable {B : Type u} [Bicategory.{w, v} B]

private theorem right_trans {A C D : B} {p q r : A ⟶ C} (i : p ≅ q) (j : q ≅ r) (k : C ⟶ D) :
    whiskerRightIso (i ≪≫ j) k = whiskerRightIso i k ≪≫ whiskerRightIso j k := by
  apply Iso.ext
  simp only [whiskerRightIso_hom, Iso.trans_hom, comp_whiskerRight]

private theorem left_trans {A C D : B} (k : A ⟶ C) {p q r : C ⟶ D} (i : p ≅ q) (j : q ≅ r) :
    whiskerLeftIso k (i ≪≫ j) = whiskerLeftIso k i ≪≫ whiskerLeftIso k j := by
  apply Iso.ext
  simp only [whiskerLeftIso_hom, Iso.trans_hom, whiskerLeft_comp]

private theorem right_symm {A C D : B} {p q : A ⟶ C} (i : p ≅ q) (k : C ⟶ D) :
    whiskerRightIso i.symm k = (whiskerRightIso i k).symm := by
  apply Iso.ext
  rfl

private theorem left_symm {A C D : B} (k : A ⟶ C) {p q : C ⟶ D} (i : p ≅ q) :
    whiskerLeftIso k i.symm = (whiskerLeftIso k i).symm := by
  apply Iso.ext
  rfl

private theorem step {J : Type uJ} [Category.{vJ} J] {a b c d : J}
    {i : a ≅ b} {j : b ≅ c} {k : a ≅ c} (h : i ≪≫ j = k) (l : c ≅ d) :
    i ≪≫ j ≪≫ l = k ≪≫ l := (Iso.trans_assoc _ _ _).symm.trans (congrArg (· ≪≫ l) h)

private theorem step₃ {J : Type uJ} [Category.{vJ} J] {a b c d e : J}
    {i : a ≅ b} {j : b ≅ c} {k : c ≅ d} {m : a ≅ d} (h : i ≪≫ j ≪≫ k = m) (l : d ≅ e) :
    i ≪≫ j ≪≫ k ≪≫ l = m ≪≫ l := by
  simpa only [Iso.trans_assoc] using congrArg (· ≪≫ l) h

private theorem normalize_symm {A C : B} {x : A ⟶ A} {y : C ⟶ C} (u : x ≅ 𝟙 A) (v : y ≅ 𝟙 C)
    {f g : A ⟶ C} (j : x ≫ g ≅ f ≫ y) :
    (normalize u v j).symm = (leftCanonical x u g).symm ≪≫ j ≪≫ rightCanonical y v f := by
  simp only [normalize, Iso.trans_symm, Iso.trans_assoc]
  rfl

private theorem leftCanonical_assoc_cancel {A C D : B} {x : A ⟶ A} (u : x ≅ 𝟙 A) (f : A ⟶ C) (g : C ⟶ D) :
    (whiskerRightIso (leftCanonical x u f) g).symm ≪≫ α_ x f g = (leftCanonical x u (f ≫ g)).symm := by
  rw [← leftCanonical_assoc u f g, Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

private theorem leftCanonical_natural_cancel {A C : B} {x : A ⟶ A} (u : x ≅ 𝟙 A) {f g : A ⟶ C} (i : f ≅ g) :
    (leftCanonical x u f).symm ≪≫ whiskerLeftIso x i = i ≪≫ (leftCanonical x u g).symm := by
  have h := congrArg (fun p => (leftCanonical x u f).symm ≪≫ p ≪≫ (leftCanonical x u g).symm)
    (leftCanonical_natural u i)
  simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.symm_self_id_assoc, Iso.trans_refl, Iso.refl_trans] using h

private theorem left_middle_cancel {A C D : B} {x : A ⟶ A} {y : C ⟶ C}
    (u : x ≅ 𝟙 A) (v : y ≅ 𝟙 C) {f g : A ⟶ C} (j : x ≫ g ≅ f ≫ y) (k : C ⟶ D) :
    (whiskerRightIso (leftCanonical x u g) k).symm ≪≫ whiskerRightIso j k ≪≫ α_ f y k =
      whiskerRightIso (normalize u v j).symm k ≪≫ (whiskerLeftIso f (leftCanonical y v k)).symm := by
  rw [normalize_symm, right_trans, right_trans, right_symm, ← middleCanonical_assoc f v k]
  simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

private theorem left_middle_post {A C D : B} (k : A ⟶ C) {x : C ⟶ C} {y : D ⟶ D}
    (u : x ≅ 𝟙 C) (v : y ≅ 𝟙 D) {f g : C ⟶ D} (j : x ≫ g ≅ f ≫ y) :
    (whiskerLeftIso k (leftCanonical x u g)).symm ≪≫ whiskerLeftIso k j ≪≫ whiskerLeftIso k (rightCanonical y v f) =
      whiskerLeftIso k (normalize u v j).symm := by
  rw [normalize_symm, left_trans, left_trans, left_symm]

private theorem right_middle_cancel {A C D : B} (k : A ⟶ C) {x : C ⟶ C} {y : D ⟶ D}
    (u : x ≅ 𝟙 C) (v : y ≅ 𝟙 D) {f g : C ⟶ D} (j : x ≫ g ≅ f ≫ y) :
    (whiskerLeftIso k (leftCanonical x u g)).symm ≪≫ whiskerLeftIso k j ≪≫ (α_ k f y).symm =
      whiskerLeftIso k (normalize u v j).symm ≪≫ (rightCanonical y v (k ≫ f)).symm := by
  rw [normalize_symm, left_trans, left_trans, left_symm, ← rightCanonical_assoc k f v]
  simp

section Edges
variable {R₀ R₁ T₀ T₁ R₀' R₁' T₀' T₁' : B}
  {x₀ : R₀ ⟶ R₀'} {y₀ : R₁ ⟶ R₁'} {x₁ : T₀ ⟶ T₀'} {y₁ : T₁ ⟶ T₁'}
  {a₀ : R₀ ⟶ R₁} {b₀ : R₀' ⟶ R₁'} {a₁ : T₀ ⟶ T₁} {b₁ : T₀' ⟶ T₁'}
  {d₀ : R₀ ⟶ T₀} {c₀ : R₀' ⟶ T₀'} {d₁ : R₁ ⟶ T₁} {c₁ : R₁' ⟶ T₁'}
  (x : x₀ ≫ c₀ ≅ d₀ ≫ x₁) (y : y₀ ≫ c₁ ≅ d₁ ≫ y₁)
  (a : a₀ ≫ d₁ ≅ d₀ ≫ a₁) (b : b₀ ≫ c₁ ≅ c₀ ≫ b₁)
  (θ₀ : x₀ ≫ b₀ ≅ a₀ ≫ y₀) (θ₁ : x₁ ≫ b₁ ≅ a₁ ≫ y₁)

/-- Cross both selected remaining edges in the route along the first and then the direct boundary. -/
def rectangleLeft : (x₀ ≫ b₀) ≫ c₁ ≅ d₀ ≫ (a₁ ≫ y₁) :=
  α_ x₀ b₀ c₁ ≪≫ whiskerLeftIso x₀ b ≪≫ (α_ x₀ c₀ b₁).symm ≪≫
    whiskerRightIso x b₁ ≪≫ α_ d₀ x₁ b₁ ≪≫ whiskerLeftIso d₀ θ₁

/-- Cross both old remaining edges in the route along the direct and then the first boundary. -/
def rectangleRight : (x₀ ≫ b₀) ≫ c₁ ≅ d₀ ≫ (a₁ ≫ y₁) :=
  whiskerRightIso θ₀ c₁ ≪≫ α_ a₀ y₀ c₁ ≪≫ whiskerLeftIso a₀ y ≪≫
    (α_ a₀ d₁ y₁).symm ≪≫ whiskerRightIso a y₁ ≪≫ α_ d₀ a₁ y₁

end Edges

section Rectangle
variable {R₀ R₁ T₀ T₁ : B}
  {x₀ : R₀ ⟶ R₀} {y₀ : R₁ ⟶ R₁} {x₁ : T₀ ⟶ T₀} {y₁ : T₁ ⟶ T₁}
  {a₀ b₀ : R₀ ⟶ R₁} {a₁ b₁ : T₀ ⟶ T₁}
  {d₀ c₀ : R₀ ⟶ T₀} {d₁ c₁ : R₁ ⟶ T₁}
  (x : x₀ ≫ c₀ ≅ d₀ ≫ x₁) (y : y₀ ≫ c₁ ≅ d₁ ≫ y₁)
  (a : a₀ ≫ d₁ ≅ d₀ ≫ a₁) (b : b₀ ≫ c₁ ≅ c₀ ≫ b₁)
  (θ₀ : x₀ ≫ b₀ ≅ a₀ ≫ y₀) (θ₁ : x₁ ≫ b₁ ≅ a₁ ≫ y₁)

variable (u₀ : x₀ ≅ 𝟙 R₀) (v₀ : y₀ ≅ 𝟙 R₁) (u₁ : x₁ ≅ 𝟙 T₀) (v₁ : y₁ ≅ 𝟙 T₁)

private theorem rectangleLeft_normalizes :
    (whiskerRightIso (leftCanonical x₀ u₀ b₀) c₁).symm ≪≫ rectangleLeft x b θ₁ ≪≫
      whiskerLeftIso d₀ (rightCanonical y₁ v₁ a₁) =
    b ≪≫ whiskerRightIso (normalize u₀ u₁ x).symm b₁ ≪≫ whiskerLeftIso d₀ (normalize u₁ v₁ θ₁).symm := by
  simp only [rectangleLeft, Iso.trans_assoc]
  rw [step (leftCanonical_assoc_cancel u₀ b₀ c₁), step (leftCanonical_natural_cancel u₀ b), Iso.trans_assoc]
  have hc : (leftCanonical x₀ u₀ (c₀ ≫ b₁)).symm ≪≫ (α_ x₀ c₀ b₁).symm =
      (whiskerRightIso (leftCanonical x₀ u₀ c₀) b₁).symm := by rw [← leftCanonical_assoc u₀ c₀ b₁, Iso.trans_symm]
  rw [step hc, step₃ (left_middle_cancel u₀ u₁ x b₁), Iso.trans_assoc, left_middle_post d₀ u₁ v₁ θ₁]

private theorem rectangleRight_normalizes :
    (whiskerRightIso (leftCanonical x₀ u₀ b₀) c₁).symm ≪≫ rectangleRight y a θ₀ ≪≫
      whiskerLeftIso d₀ (rightCanonical y₁ v₁ a₁) =
    whiskerRightIso (normalize u₀ v₀ θ₀).symm c₁ ≪≫ whiskerLeftIso a₀ (normalize v₀ v₁ y).symm ≪≫ a := by
  simp only [rectangleRight, Iso.trans_assoc]
  rw [step₃ (left_middle_cancel u₀ v₀ θ₀ c₁), Iso.trans_assoc]
  rw [step₃ (right_middle_cancel a₀ v₀ v₁ y), Iso.trans_assoc]
  rw [rightCanonical_assoc d₀ a₁ v₁, rightCanonical_natural v₁ a]
  simp only [Iso.symm_self_id_assoc]

private theorem iso_whisker_exchange {A C D : B} {f f' : A ⟶ C} {g g' : C ⟶ D} (i : f ≅ f') (j : g ≅ g') :
    whiskerLeftIso f j ≪≫ whiskerRightIso i g' = whiskerRightIso i g ≪≫ whiskerLeftIso f' j := by
  apply Iso.ext
  exact whisker_exchange i.hom j.hom

/-- A commuting whole rectangle still commutes after cancelling its actual four identity images. -/
theorem rectangle_normalizes (h : rectangleLeft x b θ₁ = rectangleRight y a θ₀) :
    whiskerRightIso (normalize u₀ v₀ θ₀) d₁ ≪≫ whiskerLeftIso b₀ (normalize v₀ v₁ y) ≪≫ b =
      a ≪≫ whiskerRightIso (normalize u₀ u₁ x) a₁ ≪≫ whiskerLeftIso c₀ (normalize u₁ v₁ θ₁) := by
  have hh := congrArg (fun s => (whiskerRightIso (leftCanonical x₀ u₀ b₀) c₁).symm ≪≫ s ≪≫
    whiskerLeftIso d₀ (rightCanonical y₁ v₁ a₁)) h
  rw [rectangleLeft_normalizes x b θ₁ u₀ u₁ v₁, rectangleRight_normalizes y a θ₀ u₀ v₀ v₁] at hh
  have hh' := congrArg (fun s => whiskerLeftIso a₀ (normalize v₀ v₁ y) ≪≫
    whiskerRightIso (normalize u₀ v₀ θ₀) c₁ ≪≫ s ≪≫
    whiskerLeftIso d₀ (normalize u₁ v₁ θ₁) ≪≫ whiskerRightIso (normalize u₀ u₁ x) b₁) hh
  simp only [right_symm, left_symm, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.symm_self_id_assoc,
    Iso.symm_self_id, Iso.trans_refl] at hh'
  rw [step (iso_whisker_exchange (normalize u₀ v₀ θ₀) (normalize v₀ v₁ y)),
    iso_whisker_exchange (normalize u₀ u₁ x) (normalize u₁ v₁ θ₁)] at hh'
  simpa only [Iso.trans_assoc] using hh'

end Rectangle

end CategoryTheory.Bicategory.NormalizedRectangle
