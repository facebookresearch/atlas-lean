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

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.EqualityIso

/-!
# A cubical rectangle with identity outer margins

The original rectangle comparison keeps its given middle Iso when its
two outer margin arrows are identities. Both original expansion equalities
and every unitor and associator remain in the endpoint transports.
-/

@[expose] public section

namespace CategoryTheory.Gray.CubicalData

open Category Bicategory

universe w v u

variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]

/-- The whole original rectangle Iso with identity margins is its given middle Iso in transport. -/
theorem rectangleComparison_units {x x₂ y₁ y₂ : D}
    (a : x ⟶ x) (b : x ⟶ x₂) (d : x₂ ⟶ y₂)
    (e : x ⟶ y₁) (t : y₁ ⟶ y₂) (v : y₂ ⟶ y₂)
    (ab : x ⟶ x₂) (dv : x₂ ⟶ y₂)
    (hab : ab = a ≫ b) (hdv : dv = d ≫ v)
    (ha : a = 𝟙 x) (hv : v = 𝟙 y₂) (gamma : b ≫ d ≅ e ≫ t) :
    rectangleComparison a b d e t v ab dv hab hdv gamma =
      eqToIso (show ab ≫ dv = b ≫ d by simp [hab, hdv, ha, hv]) ≪≫ gamma ≪≫
        (eqToIso (show (a ≫ e) ≫ (t ≫ v) = e ≫ t by simp [ha, hv])).symm := by
  cases ha
  cases hv
  have hAb : ab = b := by simpa using hab
  cases hAb
  have hDv : dv = d := by simpa using hdv
  cases hDv
  apply Iso.ext
  simp only [rectangleComparison, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso, whiskerRightIso, Bicategory.Strict.associator_eqToIso,
    Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.assoc, Category.id_comp]

end CategoryTheory.Gray.CubicalData

#print axioms CategoryTheory.Gray.CubicalData.rectangleComparison_units
