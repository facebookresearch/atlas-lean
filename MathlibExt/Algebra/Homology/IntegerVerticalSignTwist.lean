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

public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Untwisting the original vertical integer sign

For a fixed horizontal degree `q`, multiplying the resolution differential
by `q.negOnePow` gives an actual complex. The phase `(p*q).negOnePow` in
resolution degree `p` identifies it with the original complex. Objects and
all original maps are retained; no homology comparison is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual constant vertical sign in the given horizontal degree. -/
def verticalIntegerSignTwist (K : CochainComplex C ℤ) (q : ℤ) : CochainComplex C ℤ where
  X p := K.X p
  d p p' := q.negOnePow • K.d p p'
  shape p p' h := by rw [K.shape p p' h, smul_zero]
  d_comp_d' p p' p'' hp hp' := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul,
      smul_smul, Int.units_mul_self, one_smul, K.d_comp_d]

/-- The original phase law at consecutive resolution degrees. -/
theorem verticalIntegerSign_phase (p q : ℤ) :
    (p * q).negOnePow = q.negOnePow * ((p + 1) * q).negOnePow := by
  rw [add_mul, one_mul, Int.negOnePow_add]
  calc
    (p * q).negOnePow = (p * q).negOnePow * (q.negOnePow * q.negOnePow) := by
      rw [Int.units_mul_self, mul_one]
    _ = q.negOnePow * ((p * q).negOnePow * q.negOnePow) := by ac_rfl

/-- The actual signed complex identifies with the original complex by
the original degreewise phase, with no result or model supplied as input. -/
def verticalIntegerSignTwistIso (K : CochainComplex C ℤ) (q : ℤ) :
    K.verticalIntegerSignTwist q ≅ K where
  hom :=
    { f p := (p * q).negOnePow • 𝟙 (K.X p)
      comm' p p' h := by
        change p + 1 = p' at h
        have hp : p' = p + 1 := h.symm
        subst p'
        change ((p * q).negOnePow • 𝟙 _) ≫ K.d p (p + 1) =
          (q.negOnePow • K.d p (p + 1)) ≫ (((p + 1) * q).negOnePow • 𝟙 _)
        rw [Linear.units_smul_comp, Category.id_comp, Linear.units_smul_comp,
          Linear.comp_units_smul, Category.comp_id, smul_smul]
        rw [← verticalIntegerSign_phase] }
  inv :=
    { f p := (p * q).negOnePow • 𝟙 (K.X p)
      comm' p p' h := by
        change p + 1 = p' at h
        have hp : p' = p + 1 := h.symm
        subst p'
        change ((p * q).negOnePow • 𝟙 _) ≫ (q.negOnePow • K.d p (p + 1)) =
          K.d p (p + 1) ≫ (((p + 1) * q).negOnePow • 𝟙 _)
        rw [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp,
          smul_smul, Linear.comp_units_smul, Category.comp_id]
        congr 1
        rw [add_mul, one_mul, Int.negOnePow_add]
        ac_rfl }
  hom_inv_id := by
    ext p
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      Linear.units_smul_comp, Linear.comp_units_smul, Category.comp_id,
      smul_smul, Int.units_mul_self, one_smul]
  inv_hom_id := by
    ext p
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      Linear.units_smul_comp, Linear.comp_units_smul, Category.comp_id,
      smul_smul, Int.units_mul_self, one_smul]

/-- The native homology comparison is induced by the actual phase map. -/
def verticalIntegerSignTwistHomologyIso (K : CochainComplex C ℤ) (q p : ℤ) :
    (K.verticalIntegerSignTwist q).homology p ≅ K.homology p :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) p).mapIso
    (K.verticalIntegerSignTwistIso q)

end CochainComplex
