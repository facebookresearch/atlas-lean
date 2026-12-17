/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FlatScalarExtensionTorCoherence
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Rational base change of an original integral torsion class

The coefficient is `ℤ/6` and the resolved input is the original free
module `ℤ`. The class represented by `3 ⊗ 1` is nonzero in native Tor in
degree zero. Rational scalar extension kills this actual class. The
comparison is the existing flat native Tor comparison, and the source
positive-degree Tor groups vanish because the input is projective.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ChangeOfRings

namespace ModuleCat.FlatScalarExtensionTorRationalTorsion

abbrev originalCoefficient : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 6)
abbrev originalInput : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- The native integral Tor object uses the original torsion coefficient
and original projective input. -/
abbrev originalTor (q : ℕ) : ModuleCat.{0} ℤ :=
  ((Tor (ModuleCat.{0} ℤ) q).obj originalCoefficient).obj originalInput

/-- The actual tensor class before rational scalar extension. -/
def originalTensorClass : ZMod 6 ⊗[ℤ] ℤ :=
  (3 : ZMod 6) ⊗ₜ[ℤ] (1 : ℤ)

/-- The original tensor class is nonzero; the right unitor reads it as
the nonzero residue `3` modulo `6`. -/
theorem originalTensorClass_ne_zero : originalTensorClass ≠ 0 := by
  intro h
  have hread := congrArg (TensorProduct.rid ℤ (ZMod 6)) h
  have hthree : (3 : ZMod 6) = 0 := by
    simpa [originalTensorClass] using hread
  norm_num at hthree

/-- The scalar `6` annihilates the original tensor class. -/
theorem six_smul_originalTensorClass : (6 : ℤ) • originalTensorClass = 0 := by
  unfold originalTensorClass
  rw [TensorProduct.smul_tmul']
  have h : (6 : ℤ) • (3 : ZMod 6) = 0 := by norm_num
  rw [h, TensorProduct.zero_tmul]

/-- The native degree-zero comparison to the actual tensor object. -/
def originalTorZeroEquiv : originalTor 0 ≃ₗ[ℤ] (ZMod 6 ⊗[ℤ] ℤ) :=
  (((tensoringLeft (ModuleCat.{0} ℤ)).obj originalCoefficient).leftDerivedZeroIsoSelf.app
    originalInput).toLinearEquiv

/-- This is a defined native Tor class, obtained through the degree-zero
comparison from the original tensor representative. -/
def originalTorZeroClass : originalTor 0 :=
  originalTorZeroEquiv.symm originalTensorClass

/-- The native degree-zero reader returns the original representative. -/
theorem originalTorZeroClass_read :
    originalTorZeroEquiv originalTorZeroClass = originalTensorClass := by
  exact originalTorZeroEquiv.apply_symm_apply originalTensorClass

/-- The actual native Tor class is nonzero before base change. -/
theorem originalTorZeroClass_ne_zero : originalTorZeroClass ≠ 0 := by
  intro h
  have hread := congrArg originalTorZeroEquiv h
  have hzero : originalTensorClass = 0 := by
    simpa only [originalTorZeroClass, LinearEquiv.apply_symm_apply, map_zero] using hread
  exact originalTensorClass_ne_zero hzero

/-- The same scalar annihilator belongs to the defined native class. -/
theorem six_smul_originalTorZeroClass : (6 : ℤ) • originalTorZeroClass = 0 := by
  apply originalTorZeroEquiv.injective
  simpa only [map_smul, map_zero, originalTorZeroClass, LinearEquiv.apply_symm_apply] using
    six_smul_originalTensorClass

/-- Rationalization kills an actual integral element annihilated by `6`.
The proof moves the invertible rational scalar through the tensor. -/
theorem rational_tensor_eq_zero_of_six_smul_eq_zero
    {M : Type*} [AddCommGroup M] [Module ℤ M] (x : M)
    (hx : (6 : ℤ) • x = 0) : (1 : ℚ) ⊗ₜ[ℤ] x = 0 := by
  calc
    (1 : ℚ) ⊗ₜ[ℤ] x = ((6 : ℤ) • (1 / 6 : ℚ)) ⊗ₜ[ℤ] x := by
      congr 1
      norm_num
    _ = (1 / 6 : ℚ) ⊗ₜ[ℤ] ((6 : ℤ) • x) := TensorProduct.smul_tmul _ _ _
    _ = 0 := by rw [hx, TensorProduct.tmul_zero]

/-- The original nonzero tensor class disappears under rationalization. -/
theorem rationalized_originalTensorClass_eq_zero :
    (1 : ℚ) ⊗ₜ[ℤ] originalTensorClass = 0 :=
  rational_tensor_eq_zero_of_six_smul_eq_zero originalTensorClass
    six_smul_originalTensorClass

/-- Rationalization kills the actual native Tor class, not an assumed
cycle or an assumed outcome of a comparison. -/
theorem rationalized_originalTorZeroClass_eq_zero :
    (1 : ℚ) ⊗ₜ[ℤ] originalTorZeroClass = 0 :=
  rational_tensor_eq_zero_of_six_smul_eq_zero originalTorZeroClass
    six_smul_originalTorZeroClass

/-- Rational extension is flat because it is the fraction localization
of the integral domain `ℤ`. -/
local instance rationalFlat : Module.Flat ℤ ℚ :=
  IsLocalization.flat ℚ (nonZeroDivisors ℤ)

/-- Apply the existing native flat Tor comparison to the original two
modules, with the canonical tensor structures in both universes. -/
def rationalTorComparison (q : ℕ) :=
  letI : MonoidalCategoryStruct (ModuleCat.{0} ℤ) :=
    ModuleCat.UniverseTensor.tensorStructure.{0, 0} (R := ℤ)
  letI : MonoidalCategoryStruct (ModuleCat.{0} ℚ) :=
    ModuleCat.UniverseTensor.tensorStructure.{0, 0} (R := ℚ)
  letI : MonoidalCategory (ModuleCat.{0} ℤ) :=
    ModuleCat.UniverseTensor.monoidalCategory.{0, 0} (R := ℤ)
  letI : MonoidalCategory (ModuleCat.{0} ℚ) :=
    ModuleCat.UniverseTensor.monoidalCategory.{0, 0} (R := ℚ)
  letI : MonoidalPreadditive (ModuleCat.{0} ℤ) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{0, 0} (R := ℤ)
  letI : MonoidalPreadditive (ModuleCat.{0} ℚ) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{0, 0} (R := ℚ)
  ModuleCat.UniverseTensor.flatScalarExtensionTorBaseChangeIso.{0, 0, 0}
    ℤ ℚ originalCoefficient originalInput q

/-- The actual degree-zero flat comparison kills the rationalized
original class. -/
theorem rationalTorComparison_kills_original_class :
    (rationalTorComparison 0).hom ((1 : ℚ) ⊗ₜ[ℤ] originalTorZeroClass) = 0 := by
  rw [rationalized_originalTorZeroClass_eq_zero]
  exact map_zero _

/-- Source Tor in every positive degree vanishes for the original free
input. No source Tor vanishing is supplied as a premise. -/
theorem original_positive_Tor_isZero (q : ℕ) : IsZero (originalTor (q + 1)) := by
  exact CategoryTheory.isZero_Tor_succ_of_projective originalCoefficient originalInput q

end ModuleCat.FlatScalarExtensionTorRationalTorsion
