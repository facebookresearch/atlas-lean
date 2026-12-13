/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.PositiveStageKernelQuotient
public import MathlibExtTest.Algebra.Homology.SpectralSequence.ProductCancellationIntegerTests
public import Mathlib.Tactic.NormNum

/-!
# Original positive-stage classes and a noninvertible coefficient map

Use the original page-two cycle of the integer/ℤ/8 cancellation sequence.
The first-stage cycle comparison gives its stage representative; the native
cokernel projection gives a class in that same positive finite quotient.
Its forward chart is the scalar multiple of the original third-page cochain.
Scalar two has nonzero readout on the class of one and annihilates the
nonzero class of four. These are actual full-morphism quotient maps.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.PositiveStageCoefficient

open CategoryTheory Limits HomologicalComplex CategoryTheory.SpectralSequence
open CategoryTheory.SpectralSequence.ProductCancellation
open MathlibExtTest.ProductCancellationInteger

local notation "S" => sequence ℤ ℤ (ZMod 8)
local notation "K" => S.page 2 le_rfl
local notation "s1" => initialPageStage S (0, 0) 1
local notation "e1" => initialPageStageOneCyclesIso S (0, 0)
local notation "χ1" => initialPageStageKernelQuotientIso S (0, 0) 1

/-- The original cycle, as a representative of the first positive stage. -/
def stageValue (c : ℤ) : s1.obj := e1.inv (c • cycle2)

/-- The class uses the original stage projection kernel and its native cokernel. -/
def finiteClass (c : ℤ) : cokernel (kernel.ι s1.proj) :=
  cokernel.π (kernel.ι s1.proj) (stageValue c)

def readFinite (x : cokernel (kernel.ι s1.proj)) : ZMod 8 := read3 (χ1.hom x)

private theorem cycleComparison_inv_proj :
    e1.inv ≫ s1.proj = K.homologyπ (0, 0) ≫ (S.iso 2 3 (0, 0) rfl le_rfl).hom := by
  rw [← initialPageStageOneCyclesIso_proj S (0, 0)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The original cycle inclusion, without substituting a model cycle object. -/
theorem stageValue_incl (c : ℤ) : s1.incl (stageValue c) = c • K.iCycles (0, 0) cycle2 := by
  have h : e1.inv ≫ s1.incl = K.iCycles (0, 0) := by
    rw [← initialPageStageOneCyclesIso_incl S (0, 0)]
    simp only [Iso.inv_hom_id_assoc]
  change (e1.inv ≫ s1.incl) (c • cycle2) = _
  rw [h]
  exact (K.iCycles (0, 0)).hom.map_smul c cycle2

/-- The same stage projection is the actual successor of the original homology class. -/
theorem stageValue_proj (c : ℤ) : s1.proj (stageValue c) = c • raw3 := by
  change (e1.inv ≫ s1.proj) (c • cycle2) = _
  rw [cycleComparison_inv_proj]
  change (S.iso 2 3 (0, 0) rfl le_rfl).hom.hom
    ((K.homologyπ (0, 0)).hom (c • cycle2)) = _
  rw [(K.homologyπ (0, 0)).hom.map_smul,
    (S.iso 2 3 (0, 0) rfl le_rfl).hom.hom.map_smul]
  change c • third = c • raw3
  rw [third_eq_raw3]

theorem finiteClass_forward (c : ℤ) : χ1.hom (finiteClass c) = c • raw3 := by
  change (cokernel.π (kernel.ι s1.proj) ≫ χ1.hom) (stageValue c) = _
  rw [initialPageStageKernelQuotientIso_π]
  exact stageValue_proj c

theorem finiteClass_read (c : ℤ) : readFinite (finiteClass c) = (c : ZMod 8) := by
  rw [readFinite, finiteClass_forward]
  simp [read3, raw3, coefficients3, topGenerator, zsmul_eq_mul]

/-- The inverse chart recovers this same direct cokernel class. -/
theorem finiteClass_inverse (c : ℤ) : χ1.inv (c • raw3) = finiteClass c := by
  rw [← finiteClass_forward]
  change (χ1.hom ≫ χ1.inv) (finiteClass c) = finiteClass c
  rw [Iso.hom_inv_id]

/-- The full scalar morphism has its original current-page readout on the positive quotient. -/
theorem mapped_class_read (d c : ℤ) :
    readFinite (positiveStageKernelQuotientMap (scalarHom d) (0, 0) 0 (finiteClass c)) =
      ((d * c : ℤ) : ZMod 8) := by
  have h := congrArg (fun f => read3 (f (finiteClass c)))
    (positiveStageKernelQuotientMap_chart (scalarHom d) (0, 0) 0)
  simp only [ModuleCat.comp_apply] at h
  rw [finiteClass_forward, scalarHom_apply, smul_smul] at h
  simpa [readFinite, read3, raw3, coefficients3, topGenerator, zsmul_eq_mul] using h

private theorem eight_raw3_zero : (8 : ℤ) • raw3 = 0 := by
  have h : (8 : ℤ) • coefficients3 = 0 := by
    funext j
    by_cases hj : j = 1
    · subst j
      norm_num [coefficients3, zsmul_eq_mul]
    · simp [coefficients3, hj]
  rw [raw3, ← (topGenerator ℤ ℤ (ZMod 8) 1 0 0).map_smul, h, map_zero]

theorem class_four_ne_zero : finiteClass 4 ≠ 0 := by
  intro h
  have e := finiteClass_read 4
  rw [h] at e
  norm_num [readFinite, read3] at e

/-- The actual positive quotient map kills the same nonzero class of four. -/
theorem scalar_two_class_four_zero :
    positiveStageKernelQuotientMap (scalarHom 2) (0, 0) 0 (finiteClass 4) = 0 := by
  apply (ModuleCat.mono_iff_injective χ1.hom).mp inferInstance
  change χ1.hom.hom (positiveStageKernelQuotientMap (scalarHom 2) (0, 0) 0
    (finiteClass 4)) = χ1.hom.hom 0
  rw [χ1.hom.hom.map_zero]
  have h := congrArg (fun f => f (finiteClass 4))
    (positiveStageKernelQuotientMap_chart (scalarHom 2) (0, 0) 0)
  simp only [ModuleCat.comp_apply] at h
  rw [finiteClass_forward, scalarHom_apply, smul_smul] at h
  exact h.trans (by simpa using eight_raw3_zero)

theorem positive_scalar_two_not_mono :
    ¬ Mono (positiveStageKernelQuotientMap (scalarHom 2) (0, 0) 0) := by
  intro h
  apply class_four_ne_zero
  apply (ModuleCat.mono_iff_injective
    (positiveStageKernelQuotientMap (scalarHom 2) (0, 0) 0)).mp h
  change (positiveStageKernelQuotientMap (scalarHom 2) (0, 0) 0).hom (finiteClass 4) =
    (positiveStageKernelQuotientMap (scalarHom 2) (0, 0) 0).hom 0
  rw [(positiveStageKernelQuotientMap (scalarHom 2) (0, 0) 0).hom.map_zero]
  exact scalar_two_class_four_zero

example : readFinite (finiteClass 1) = 1 := finiteClass_read 1
example : readFinite (finiteClass 4) = 4 := finiteClass_read 4
example : readFinite (positiveStageKernelQuotientMap (scalarHom 2) (0, 0) 0 (finiteClass 1)) = 2 := by
  simpa using mapped_class_read 2 1
example : readFinite (positiveStageKernelQuotientMap (scalarHom 3) (0, 0) 0 (finiteClass 1)) = 3 := by
  simpa using mapped_class_read 3 1
example : readFinite (positiveStageKernelQuotientMap (scalarHom 5) (0, 0) 0 (finiteClass 1)) = 5 := by
  simpa using mapped_class_read 5 1

end MathlibExtTest.PositiveStageCoefficient
