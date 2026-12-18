/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CommutingDoubleExactCoefficient
public import MathlibExt.Algebra.Homology.CommutingDoubleModuleModels
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.Ring
meta import Lean.Elab.Tactic.Omega

/-!
# A genuine nonflat coefficient misses an actual double-kernel element

The original integral operators are two and four, so their actual common
kernel is zero. The native tensor-right coefficient with `ZMod 8` is
additive, but its mapped double kernel contains the original nonzero
tensor `1 ⊗ 4`. Hence the actual double-kernel comparison is not epic and
not an isomorphism. No nonflatness or kernel-preservation outcome is input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatDoubleKernelCoefficient

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Limits.CommutingOperators
open scoped TensorProduct

/-- The original source is the native rank-one integer module. -/
abbrev Z := ModuleCat.of ℤ ℤ

/-- The original first integral operator is scalar two. -/
def b : Z ⟶ Z := (2 : ℤ) • 𝟙 Z

/-- The original second integral operator is scalar four. -/
def c : Z ⟶ Z := (4 : ℤ) • 𝟙 Z

/-- These actual original integral operators commute on every original element. -/
theorem operators_commute : b ≫ c = c ≫ b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (4 : ℤ) * (2 * x) = 2 * (4 * x)
  ring

/-- The original first integral operator is monic by actual integer injectivity. -/
theorem first_operator_mono : Mono b := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  change (2 : ℤ) * x = 2 * y at h
  omega

/-- Actual first injectivity makes the original native double kernel zero. -/
theorem original_doubleKernel_isZero : IsZero (doubleKernel b c operators_commute) := by
  letI : Mono b := first_operator_mono
  have hi : doubleKernelι b c operators_commute = 0 := by
    apply (cancel_mono b).mp
    rw [doubleKernelι_comp_first, zero_comp]
  exact IsZero.of_mono_eq_zero (doubleKernelι b c operators_commute) hi

/-- The actual coefficient is the native tensor-right functor with the torsion module. -/
def F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  tensorRight (ModuleCat.of ℤ (ZMod 8))

/-- This actual tensor coefficient is additive; exactness is not assumed. -/
instance coefficient_additive : F.Additive := by
  dsimp only [F]
  infer_instance

/-- The image of the original zero double kernel is an actual zero object. -/
theorem image_doubleKernel_isZero : IsZero (F.obj (doubleKernel b c operators_commute)) :=
  F.map_isZero original_doubleKernel_isZero

/-- The original tensor unit times four is an element of the actual image carrier. -/
def w : F.obj Z := (1 : ℤ) ⊗ₜ[ℤ] (4 : ZMod 8)

/-- The original tensor four is nonzero under the native left-unit readout. -/
theorem w_nonzero : w ≠ 0 := by
  intro h
  have hv := congrArg (TensorProduct.lid ℤ (ZMod 8)) h
  simp only [w, TensorProduct.lid_tmul, one_smul, map_zero] at hv
  exact (by decide : (4 : ZMod 8) ≠ 0) hv

/-- Both actual mapped operators kill the same original nonzero tensor. -/
theorem w_common_kernel : w ∈ (F.map b).hom.ker ⊓ (F.map c).hom.ker := by
  constructor
  · change F.map b w = 0
    rw [b, F.map_zsmul, F.map_id]
    change (2 : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] (4 : ZMod 8)) = 0
    rw [← TensorProduct.tmul_smul]
    have hz : (2 : ℤ) • (4 : ZMod 8) = 0 := by decide
    rw [hz, TensorProduct.tmul_zero]
  · change F.map c w = 0
    rw [c, F.map_zsmul, F.map_id]
    change (4 : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] (4 : ZMod 8)) = 0
    rw [← TensorProduct.tmul_smul]
    have hz : (4 : ℤ) • (4 : ZMod 8) = 0 := by decide
    rw [hz, TensorProduct.tmul_zero]

/-- The earned module chart gives the actual target double-kernel element. -/
def targetFour : doubleKernel (F.map b) (F.map c)
    (mapOperatorCommutes F b c operators_commute) :=
  (moduleDoubleKernelIso (F.obj Z) (F.map b) (F.map c)
    (mapOperatorCommutes F b c operators_commute)).inv ⟨w, w_common_kernel⟩

/-- The actual target total inclusion retains the original tensor four. -/
theorem targetFour_inclusion :
    doubleKernelι (F.map b) (F.map c) (mapOperatorCommutes F b c operators_commute)
        targetFour = w :=
  congrArg (fun f : ModuleCat.of ℤ ((F.map b).hom.ker ⊓ (F.map c).hom.ker) ⟶ F.obj Z =>
    f ⟨w, w_common_kernel⟩)
    (moduleDoubleKernelIso_inv_ι (F.obj Z) (F.map b) (F.map c)
      (mapOperatorCommutes F b c operators_commute))

/-- The actual native target double kernel has a genuine nonzero element. -/
theorem targetFour_nonzero : targetFour ≠ 0 := by
  intro h
  have hv := congrArg
    (doubleKernelι (F.map b) (F.map c) (mapOperatorCommutes F b c operators_commute)) h
  rw [targetFour_inclusion, map_zero] at hv
  exact w_nonzero hv

/-- The actual tensor double-kernel comparison misses its nonzero target element. -/
theorem tensor_doubleKernelComparison_not_surjective :
    ¬ Function.Surjective (doubleKernelComparison F b c operators_commute) := by
  intro h
  obtain ⟨q, hq⟩ := h targetFour
  have hq0 : q = 0 := congrArg
    (fun f : F.obj (doubleKernel b c operators_commute) ⟶
      F.obj (doubleKernel b c operators_commute) => f q)
    (image_doubleKernel_isZero.eq_of_src (𝟙 _) 0)
  rw [hq0, map_zero] at hq
  exact targetFour_nonzero hq.symm

/-- The actual comparison is not epic, so the exact-coefficient assumptions are material. -/
theorem tensor_doubleKernelComparison_not_epi :
    ¬ Epi (doubleKernelComparison F b c operators_commute) := by
  intro h
  exact tensor_doubleKernelComparison_not_surjective
    ((ModuleCat.epi_iff_surjective _).mp h)

/-- The actual nonflat coefficient double-kernel comparison is not an isomorphism. -/
theorem tensor_doubleKernelComparison_not_isIso :
    ¬ IsIso (doubleKernelComparison F b c operators_commute) := by
  intro h
  letI := h
  exact tensor_doubleKernelComparison_not_epi inferInstance

end MathlibExtTest.NonflatDoubleKernelCoefficient
