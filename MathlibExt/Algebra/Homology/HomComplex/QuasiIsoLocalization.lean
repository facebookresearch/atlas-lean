/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.QuasiIsoCoefficientTransport

/-!
# K-projective inverse classes in native localized shifted Hom

The constructed inverse class maps to the native formal inverse of the
actual quasi-isomorphism. Native localized composition then gives the
source and coefficient transport formula. Smallness hypotheses appear
only to form the chosen native w-small Hom types; the category, morphism
and localized-Hom universes stay independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory Localization

universe w v u

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K K' L L' : CochainComplex C ℤ}

section Map

variable [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K L]

/-- An actual degree-zero map represents its native localized degree-zero morphism. -/
theorem toSmallShiftedHom_mk_ofHom (f : K ⟶ L) :
    (mk (Cocycle.ofHom f)).toSmallShiftedHom =
      SmallShiftedHom.mk₀ (HomologicalComplex.quasiIso C (.up ℤ)) 0 rfl f := by
  rw [toSmallShiftedHom_mk, SmallShiftedHom.mk₀]
  apply congrArg (SmallShiftedHom.mk (HomologicalComplex.quasiIso C (.up ℤ)))
  apply Cocycle.equivHomShift.injective
  rw [AddEquiv.apply_symm_apply]
  apply Cocycle.ext
  apply Cochain.ext₀
  intro i
  simp [Cocycle.equivHomShift_apply, ShiftedHom.mk₀]

end Map

section Inverse

variable [K.IsKProjective] [K'.IsKProjective]
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K K']
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K' K]
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K K]
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K' K']

/-- The constructed cohomology inverse is the actual native localized formal inverse. -/
theorem inverseClass_toSmallShiftedHom (f : K ⟶ K') [QuasiIso f] :
    (inverseClassOfQuasiIso f).toSmallShiftedHom =
      SmallShiftedHom.mk₀Inv 0 rfl f
        (show HomologicalComplex.quasiIso C (.up ℤ) f by
          rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance) := by
  apply (SmallShiftedHom.postcompEquiv f
    (show HomologicalComplex.quasiIso C (.up ℤ) f by
      rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance) (a := 0)).injective
  change (inverseClassOfQuasiIso f).toSmallShiftedHom.comp
      (SmallShiftedHom.mk₀ _ 0 rfl f) rfl = _
  rw [← toSmallShiftedHom_postcomp, inverseClass_postcomp, toSmallShiftedHom_mk_ofHom,
    SmallShiftedHom.mk₀Inv_comp_mk₀]

variable
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K L]
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K' L]
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ L L]

/-- Source transport maps to composition with the native formal inverse, without a new sign. -/
theorem sourceEquivOfQuasiIso_toSmallShiftedHom (f : K ⟶ K') [QuasiIso f] (n : ℤ)
    (x : CohomologyClass K L n) :
    (sourceEquivOfQuasiIso f n x).toSmallShiftedHom =
      (SmallShiftedHom.mk₀Inv 0 rfl f
        (show HomologicalComplex.quasiIso C (.up ℤ) f by
          rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)).comp
        x.toSmallShiftedHom (add_zero n) := by
  rw [sourceEquivOfQuasiIso_apply, toSmallShiftedHom_comp, inverseClass_toSmallShiftedHom]

variable
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K' L']
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ L L']
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ L' L']

/-- Arbitrary actual coefficient transport is native postcomposition after the formal inverse. -/
theorem coefficientEquivOfQuasiIso_toSmallShiftedHom (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] (n : ℤ) (x : CohomologyClass K L n) :
    (coefficientEquivOfQuasiIso f g n x).toSmallShiftedHom =
      ((SmallShiftedHom.mk₀Inv 0 rfl f
        (show HomologicalComplex.quasiIso C (.up ℤ) f by
          rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)).comp
        x.toSmallShiftedHom (add_zero n)).comp
          (SmallShiftedHom.mk₀ _ 0 rfl g) (zero_add n) := by
  rw [coefficientEquivOfQuasiIso_apply, toSmallShiftedHom_postcomp,
    sourceEquivOfQuasiIso_toSmallShiftedHom]

end Inverse
end CochainComplex.HomComplex.CohomologyClass
