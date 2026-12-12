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

public import MathlibExt.CategoryTheory.Bicategory.Pasting.CompositorUnit
public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality

/-!
# Identity components from actual map comparisons

These three native strong-transformation equations follow from the given
map comparison, mapId and mapComp equations. Both specified compositors
remain in the calculation. The compositor equation uses the existing
generic bicategory unitor calculation.

The identities here are the ordinary bicategory identity components.
No weak unit pseudofunctor or chosen unit arrow is replaced.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.StrongTrans.MapComparison

open Category Bicategory

universe w v u

variable {C : Type u} [Bicategory.{w, v} C]

/-- A natural map comparison satisfies the complete identity-component square. -/
theorem naturality_naturality {a b : C} {p q p' q' : a ⟶ b}
    (i : p ≅ p') (j : q ≅ q') (sigma : p ⟶ q) (tau : p' ⟶ q')
    (h : i.hom ≫ tau = sigma ≫ j.hom) :
    (sigma ▷ 𝟙 b) ≫ (ρ_ q ≪≫ j ≪≫ (λ_ q').symm).hom =
      (ρ_ p ≪≫ i ≪≫ (λ_ p').symm).hom ≫ (𝟙 a ◁ tau) := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [Bicategory.rightUnitor_naturality_assoc]
  rw [← Category.assoc sigma j.hom (λ_ q').inv, ← h, Category.assoc]
  rw [Bicategory.leftUnitor_inv_naturality]

/-- The original mapId cap equation gives the native identity naturality law. -/
theorem naturality_id {a : C} {p q : a ⟶ a}
    (i : p ≅ q) (eP : p ≅ 𝟙 a) (eQ : q ≅ 𝟙 a)
    (h : eQ = i.symm ≪≫ eP) :
    (ρ_ p ≪≫ i ≪≫ (λ_ q).symm).hom ≫ (𝟙 a ◁ eQ.hom) =
      (eP.hom ▷ 𝟙 a) ≫ (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv := by
  have hCap : i.hom ≫ eQ.hom = eP.hom := by
    rw [h]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  have hUnit : λ_ (𝟙 a) = ρ_ (𝟙 a) := Iso.ext (Bicategory.unitors_equal (a := a))
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Bicategory.leftUnitor_inv_naturality eQ.hom]
  rw [← Category.assoc i.hom eQ.hom (λ_ (𝟙 a)).inv, hCap]
  rw [hUnit, Bicategory.rightUnitor_naturality_assoc eP.hom]

/-- The given mapComp cap equation gives the whole native compositor naturality law. -/
theorem naturality_comp {a b c : C} {p p' : a ⟶ b} {q q' : b ⟶ c} {r r' : a ⟶ c}
    (i : p ≅ p') (j : q ≅ q') (k : r ≅ r')
    (eP : r ≅ p ≫ q) (eQ : r' ≅ p' ≫ q')
    (h : k ≪≫ eQ = eP ≪≫ twoFactorComparisonIso i j) :
    (ρ_ r ≪≫ k ≪≫ (λ_ r').symm).hom ≫ (𝟙 a ◁ eQ.hom) =
      (eP.hom ▷ 𝟙 c) ≫ (α_ p q (𝟙 c)).hom ≫
        (p ◁ (ρ_ q ≪≫ j ≪≫ (λ_ q').symm).hom) ≫
          (α_ p (𝟙 b) q').inv ≫
            ((ρ_ p ≪≫ i ≪≫ (λ_ p').symm).hom ▷ q') ≫
              (α_ (𝟙 a) p' q').hom := by
  have hCap := congrArg Iso.hom h
  simp only [Iso.trans_hom, twoFactorComparisonIso, whiskerRightIso_hom,
    whiskerLeftIso_hom] at hCap
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Bicategory.leftUnitor_inv_naturality eQ.hom]
  rw [← Category.assoc k.hom eQ.hom (λ_ (p' ≫ q')).inv, hCap]
  have hWord := Pseudofunctor.copyHom_compositor_unit_word i.symm j.symm eP
  simpa only [Iso.symm_inv, Category.assoc] using hWord.symm

end CategoryTheory.Pseudofunctor.StrongTrans.MapComparison
