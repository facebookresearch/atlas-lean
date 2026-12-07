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

public import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.UnitMultiplication

/-!
# Original unit comparisons and terminal pseudofunctor coherence

The unit and multiplication equations for comparisons between original
trivializations imply their native transformation equations. Both chosen
unit isomorphisms, their independently given inverses, and every original
unitor and associator are retained. This is a direct consequence of the
unit reduction and multiplication square.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.IdentityLoop.TerminalComponent.Coherence

open Category Bicategory UnitNormalization

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
  {x y : B} {J : x ⟶ x} {K : y ⟶ y}

/-- The original unit square gives the entire native identity equation. -/
theorem comparison_identity (Mx : J ≅ 𝟙 x) (My : K ≅ 𝟙 y) (f : x ⟶ y) :
    (Bicategory.unitNaturalityIso f Mx My).inv ≫ f ◁ My.hom =
      Mx.hom ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv := by
  apply (cancel_mono (ρ_ f).hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    using unitNaturalityIso_unit Mx My f

/-- The whole original multiplication square gives the native compositor equation. -/
theorem comparison_composition (Mx : J ≅ 𝟙 x) (My : K ≅ 𝟙 y) (f : x ⟶ y) :
    (Bicategory.unitNaturalityIso f Mx My).inv ≫ f ◁ (unitMultiplication My).inv =
      (unitMultiplication Mx).inv ▷ f ≫
        (α_ J J f).hom ≫ J ◁ (Bicategory.unitNaturalityIso f Mx My).inv ≫
        (α_ J f K).inv ≫ (Bicategory.unitNaturalityIso f Mx My).inv ▷ K ≫
        (α_ f K K).hom := by
  have h := unitNaturalityIso_multiplication Mx My f
  have k := congrArg
    (fun z => (unitMultiplication Mx).inv ▷ f ≫ z ≫ f ◁ (unitMultiplication My).inv) h
  simpa only [Category.assoc, Bicategory.inv_hom_whiskerRight_assoc,
    Bicategory.whiskerLeft_hom_inv, Category.id_comp, Category.comp_id] using k.symm

/-- The original multiplication of the actual identity is the given right unitor. -/
theorem multiplication_identity (x : B) :
    unitMultiplication (Iso.refl (𝟙 x)) = ρ_ (𝟙 x) := by
  apply Iso.ext
  simp only [unitMultiplication, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.refl_hom, Bicategory.whiskerLeft_id, Category.id_comp]

/-- The same original unit gives the full forward terminal comparison word. -/
theorem comparison_to_identity (M : J ≅ 𝟙 x) :
    (Bicategory.unitNaturalityIso (𝟙 x) M (Iso.refl (𝟙 x))).symm =
      (ρ_ J) ≪≫ M ≪≫ (λ_ (𝟙 x)).symm := by
  apply Iso.ext
  apply (cancel_mono (ρ_ (𝟙 x)).hom).mp
  simpa only [Iso.symm_hom, Bicategory.unitNaturalityIso_inv, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, Iso.refl_inv, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id, Category.assoc, Bicategory.unitors_equal, Bicategory.unitors_inv_equal,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id] using Bicategory.rightUnitor_naturality M.hom

/-- Its independent inverse is the original reverse terminal comparison word. -/
theorem comparison_from_identity (M : J ≅ 𝟙 x) :
    (Bicategory.unitNaturalityIso (𝟙 x) (Iso.refl (𝟙 x)) M).symm =
      (ρ_ (𝟙 x)) ≪≫ M.symm ≪≫ (λ_ J).symm := by
  apply Iso.ext
  apply (cancel_mono (λ_ J).hom).mp
  simpa only [Iso.symm_hom, Bicategory.unitNaturalityIso_inv, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id,
    Category.assoc, Bicategory.unitors_equal, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Iso.hom_inv_id_assoc] using Bicategory.leftUnitor_naturality M.inv

/-- Original inversion of the left-unit multiplication retains the same M inverse. -/
theorem multiplication_inverse (M : J ≅ 𝟙 x) :
    (unitMultiplication M).symm =
      (λ_ J).symm ≪≫ whiskerRightIso M.symm J := by
  rw [unitMultiplication_left]
  apply Iso.ext
  rfl

end CategoryTheory.Bicategory.IdentityLoop.TerminalComponent.Coherence
