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
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Actual unit-square constraints and their horizontal composition

The cap-dressed unit square retains both given identity comparison isos.
Its horizontal composition follows from the actual identity strong
transformation's composition naturality and the existing three-vertical-cell
congruence theorem. Mapping the original unit square uses the genuine
mapComp_id_left/right equations of the given complete pseudofunctor.
No output compatibility law or strictness condition is supplied.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open Category Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w v u

variable {C : Type u} [Bicategory.{w, v} C]

/-- The actual two-cap unit naturality square of a given 1-cell. -/
def unitNaturalityIso {x y : C} (p : x ⟶ y)
    {a : x ⟶ x} {b : y ⟶ y} (eA : a ≅ 𝟙 x) (eB : b ≅ 𝟙 y) :
    p ≫ b ≅ a ≫ p :=
  whiskerLeftIso p eB ≪≫ ρ_ p ≪≫ (λ_ p).symm ≪≫ whiskerRightIso eA.symm p

/-- Forward component of the two-cap unit naturality square. -/
@[simp] theorem unitNaturalityIso_hom {x y : C} (p : x ⟶ y)
    {a : x ⟶ x} {b : y ⟶ y} (eA : a ≅ 𝟙 x) (eB : b ≅ 𝟙 y) :
    (unitNaturalityIso p eA eB).hom =
      p ◁ eB.hom ≫ (ρ_ p).hom ≫ (λ_ p).inv ≫ eA.inv ▷ p := rfl

/-- Inverse component of the two-cap unit naturality square. -/
@[simp] theorem unitNaturalityIso_inv {x y : C} (p : x ⟶ y)
    {a : x ⟶ x} {b : y ⟶ y} (eA : a ≅ 𝟙 x) (eB : b ≅ 𝟙 y) :
    (unitNaturalityIso p eA eB).inv =
      eA.hom ▷ p ≫ (λ_ p).hom ≫ (ρ_ p).inv ≫ p ◁ eB.inv := by
  simp only [unitNaturalityIso, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]

/-- Horizontal unit-square pasting retains the two outer given caps and cancels the middle one. -/
theorem unitNaturalityIso_comp {x y z : C} (p : x ⟶ y) (q : y ⟶ z)
    {a : x ⟶ x} {b : y ⟶ y} {c : z ⟶ z}
    (eA : a ≅ 𝟙 x) (eB : b ≅ 𝟙 y) (eC : c ≅ 𝟙 z) :
    (twoFactorNaturalityIso (unitNaturalityIso p eA eB).symm
      (unitNaturalityIso q eB eC).symm).symm = unitNaturalityIso (p ≫ q) eA eC := by
  let nP := (unitNaturalityIso p eA eB).symm
  let nQ := (unitNaturalityIso q eB eC).symm
  let uP := (unitNaturalityIso p (Iso.refl (𝟙 x)) (Iso.refl (𝟙 y))).symm
  let uQ := (unitNaturalityIso q (Iso.refl (𝟙 y)) (Iso.refl (𝟙 z))).symm
  have hBase : twoFactorNaturalityIso uP uQ =
      (unitNaturalityIso (p ≫ q) (Iso.refl (𝟙 x)) (Iso.refl (𝟙 z))).symm := by
    let eta : Pseudofunctor.StrongTrans (Pseudofunctor.id C) (Pseudofunctor.id C) :=
      Pseudofunctor.StrongTrans.id (Pseudofunctor.id C)
    have hValue := Pseudofunctor.StrongTrans.naturality_comp_iso eta p q
    change (ρ_ (p ≫ q) ≪≫ (λ_ (p ≫ q)).symm) =
      whiskerRightIso (Iso.refl (p ≫ q)) (𝟙 z) ≪≫
        α_ p q (𝟙 z) ≪≫ whiskerLeftIso p (ρ_ q ≪≫ (λ_ q).symm) ≪≫
        (α_ p (𝟙 y) q).symm ≪≫ whiskerRightIso (ρ_ p ≪≫ (λ_ p).symm) q ≪≫
        α_ (𝟙 x) p q ≪≫ whiskerLeftIso (𝟙 x) (Iso.refl (p ≫ q)).symm at hValue
    have hInv := congrArg Iso.inv hValue
    dsimp only [Iso.trans, Iso.symm, Iso.refl,
      whiskerLeftIso, whiskerRightIso] at hInv
    simp only [whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Category.comp_id, Category.assoc] at hInv
    apply Iso.ext
    simpa only [uP, uQ, unitNaturalityIso, twoFactorNaturalityIso,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Category.comp_id, Category.assoc] using hInv.symm
  have hP : (eA.hom ▷ p) ≫ uP.hom = nP.hom ≫ (p ◁ eB.hom) := by
    simp only [nP, uP, unitNaturalityIso,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Category.comp_id, Category.assoc,
      ← whiskerLeft_comp, Iso.inv_hom_id]
  have hQ : (eB.hom ▷ q) ≫ uQ.hom = nQ.hom ≫ (q ◁ eC.hom) := by
    simp only [nQ, uQ, unitNaturalityIso,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Category.comp_id, Category.assoc,
      ← whiskerLeft_comp, Iso.inv_hom_id]
  have h := twoFactorNaturalityIso_vertical_congr eA eB eC nP uP nQ uQ hP hQ
  have hWhole : twoFactorNaturalityIso nP nQ = (unitNaturalityIso (p ≫ q) eA eC).symm := by
    apply Iso.ext
    apply (cancel_mono (whiskerLeftIso (p ≫ q) eC).hom).1
    rw [← h, hBase]
    simp only [unitNaturalityIso,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Category.comp_id, Category.assoc,
      ← whiskerLeft_comp, Iso.inv_hom_id]
  simpa only [nP, nQ, Iso.symm_symm_eq] using congrArg Iso.symm hWhole

/-- The inverse unit square satisfies the unit equation for the two selected caps. -/
theorem unitNaturalityIso_unit {x y : C} {a : x ⟶ x} {b : y ⟶ y}
    (eA : a ≅ 𝟙 x) (eB : b ≅ 𝟙 y) (p : x ⟶ y) :
    (unitNaturalityIso p eA eB).inv ≫ p ◁ eB.hom ≫ (ρ_ p).hom =
      eA.hom ▷ p ≫ (λ_ p).hom := by
  rw [unitNaturalityIso_inv]
  simp only [Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
  simp only [Category.id_comp, Category.comp_id, Iso.inv_hom_id]

/-- The unit equation uniquely determines the inverse of the canonical unit square. -/
theorem unitNaturalityIso_unique {x y : C} {a : x ⟶ x} {b : y ⟶ y}
    (eA : a ≅ 𝟙 x) (eB : b ≅ 𝟙 y) (p : x ⟶ y) (m : a ≫ p ≅ p ≫ b)
    (hm : m.hom ≫ p ◁ eB.hom ≫ (ρ_ p).hom = eA.hom ▷ p ≫ (λ_ p).hom) :
    m = (unitNaturalityIso p eA eB).symm := by
  apply Iso.ext
  apply (cancel_mono (p ◁ eB.hom ≫ (ρ_ p).hom)).mp
  exact hm.trans (unitNaturalityIso_unit eA eB p).symm

/-- Every two-cell satisfies the inverse canonical unit-square naturality equation. -/
theorem unitNaturalityIso_inv_naturality {x y : C} {a : x ⟶ x} {b : y ⟶ y}
    (eA : a ≅ 𝟙 x) (eB : b ≅ 𝟙 y) {p q : x ⟶ y} (η : p ⟶ q) :
    a ◁ η ≫ (unitNaturalityIso q eA eB).inv =
      (unitNaturalityIso p eA eB).inv ≫ η ▷ b := by
  rw [unitNaturalityIso_inv, unitNaturalityIso_inv]
  simp only [Category.assoc]
  rw [Bicategory.whisker_exchange_assoc eA.hom η,
    Bicategory.leftUnitor_naturality_assoc η,
    Bicategory.rightUnitor_inv_naturality_assoc η,
    ← Bicategory.whisker_exchange η eB.inv]

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

/-- The mapped original unit square retains the actual source/target mapId comparisons. -/
theorem mapSquare_unit (H : A ⥤ᵖ B) {a b : A} (f : a ⟶ b) :
    H.mapSquare (λ_ f ≪≫ (ρ_ f).symm) =
      (unitNaturalityIso (H.map f) (H.mapId a) (H.mapId b)).symm := by
  have hMap : H.map₂Iso (λ_ f ≪≫ (ρ_ f).symm) =
      H.map₂Iso (λ_ f) ≪≫ (H.map₂Iso (ρ_ f)).symm := by
    change (H.toPrelaxFunctor.mapFunctor a b).mapIso (λ_ f ≪≫ (ρ_ f).symm) =
      (H.toPrelaxFunctor.mapFunctor a b).mapIso (λ_ f) ≪≫
        ((H.toPrelaxFunctor.mapFunctor a b).mapIso (ρ_ f)).symm
    rw [Functor.mapIso_trans, Functor.mapIso_symm]
  rw [mapSquare, H.mapComp_id_left, H.mapComp_id_right, hMap]
  apply Iso.ext
  simp only [unitNaturalityIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Pseudofunctor
