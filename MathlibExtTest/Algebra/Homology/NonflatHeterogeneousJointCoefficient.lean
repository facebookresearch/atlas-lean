/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointExactCoefficient
public import MathlibExt.Algebra.Homology.HeterogeneousJointModuleCharts
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Data.ZMod.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# An actual nonflat coefficient misses a heterogeneous joint-kernel element

The original equations have different targets: scalar two on the integer
module and the zero map to the two-coordinate integer module. Their
actual native joint kernel is zero. The native tensor-right coefficient
with Z8 preserves the two zero equations but its target joint kernel
contains the original nonzero tensor one tensor four. The actual
comparison misses this element, making the structural exactness hypotheses
of the general comparison theorem material.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatHeterogeneousJointCoefficient

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Limits.JointEquations
open scoped TensorProduct

/-- The original source and first equation target are the rank-one native integer module. -/
abbrev Z := ModuleCat.of ℤ ℤ

/-- The independent second equation target is the original two-coordinate integer module. -/
abbrev T := ModuleCat.of ℤ (ℤ × ℤ)

/-- The first actual original equation is native integer scalar two. -/
def b : Z ⟶ Z := (2 : ℤ) • 𝟙 Z

/-- The second original heterogeneous equation is the zero map to the independent target T. -/
def c : Z ⟶ T := 0

/-- The original first equation is monic by actual integer multiplication injectivity. -/
theorem first_equation_mono : Mono b := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  change (2 : ℤ) * x = 2 * y at h
  omega

/-- Actual original first injectivity forces the native heterogeneous joint kernel to be zero. -/
theorem original_jointKernel_isZero : IsZero (jointKernel b c) := by
  letI : Mono b := first_equation_mono
  have hi : jointKernelι b c = 0 := by
    apply (cancel_mono b).mp
    rw [jointKernelι_first, zero_comp]
  exact IsZero.of_mono_eq_zero (jointKernelι b c) hi

/-- The actual coefficient is the native tensor-right functor with the original Z8 module. -/
def F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorRight (ModuleCat.of ℤ (ZMod 8))

/-- This original tensor coefficient is additive; kernel preservation is not an input. -/
instance coefficient_additive : F.Additive := by
  dsimp only [F]
  infer_instance

/-- The image of the original joint zero object is an actual zero object. -/
theorem image_jointKernel_isZero : IsZero (F.obj (jointKernel b c)) :=
  F.map_isZero original_jointKernel_isZero

/-- The original tensor four is an element of the actual image source module. -/
def w : F.obj Z := (1 : ℤ) ⊗ₜ[ℤ] (4 : ZMod 8)

/-- Native tensor left-unity detects that original tensor four is nonzero. -/
theorem w_nonzero : w ≠ 0 := by
  intro h
  have hv := congrArg (TensorProduct.lid ℤ (ZMod 8)) h
  simp only [w, TensorProduct.lid_tmul, one_smul, map_zero] at hv
  exact (by decide : (4 : ZMod 8) ≠ 0) hv

/-- Both actually mapped original heterogeneous equations kill the same nonzero tensor. -/
theorem w_joint_equations : w ∈ (F.map b).hom.ker ⊓ (F.map c).hom.ker := by
  constructor
  · change F.map b w = 0
    rw [b, F.map_zsmul, F.map_id]
    change (2 : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] (4 : ZMod 8)) = 0
    rw [← TensorProduct.tmul_smul]
    have hz : (2 : ℤ) • (4 : ZMod 8) = 0 := by decide
    rw [hz, TensorProduct.tmul_zero]
  · change F.map c w = 0
    rw [c, F.map_zero]
    rfl

/-- The original intersection chart earns an element of the actual heterogeneous target kernel. -/
def targetFour : jointKernel (F.map b) (F.map c) :=
  (jointModuleKernelIso (F.map b) (F.map c)).inv ⟨w, w_joint_equations⟩

/-- The actual target inclusion retains the original nonzero tensor-four value. -/
theorem targetFour_inclusion : jointKernelι (F.map b) (F.map c) targetFour = w :=
  congrArg (fun f : ModuleCat.of ℤ ((F.map b).hom.ker ⊓ (F.map c).hom.ker) ⟶ F.obj Z =>
    f ⟨w, w_joint_equations⟩) (jointModuleKernelIso_inv_ι (F.map b) (F.map c))

/-- The actual heterogeneous target joint kernel has a genuine nonzero element. -/
theorem targetFour_nonzero : targetFour ≠ 0 := by
  intro h
  have hv := congrArg (jointKernelι (F.map b) (F.map c)) h
  rw [targetFour_inclusion, map_zero] at hv
  exact w_nonzero hv

/-- The actual tensor coefficient comparison misses its retained target-four element. -/
theorem tensor_jointKernelComparison_not_surjective :
    ¬ Function.Surjective (jointKernelComparison F b c) := by
  intro h
  obtain ⟨q, hq⟩ := h targetFour
  have hq0 : q = 0 := congrArg
    (fun f : F.obj (jointKernel b c) ⟶ F.obj (jointKernel b c) => f q)
    (image_jointKernel_isZero.eq_of_src (𝟙 _) 0)
  rw [hq0, map_zero] at hq
  exact targetFour_nonzero hq.symm

/-- The actual native heterogeneous comparison is not epic under this nonflat coefficient. -/
theorem tensor_jointKernelComparison_not_epi : ¬ Epi (jointKernelComparison F b c) := by
  intro h
  exact tensor_jointKernelComparison_not_surjective ((ModuleCat.epi_iff_surjective _).mp h)

/-- The local exact-transport assumptions are material: this actual comparison is not an Iso. -/
theorem tensor_jointKernelComparison_not_isIso : ¬ IsIso (jointKernelComparison F b c) := by
  intro h
  letI := h
  exact tensor_jointKernelComparison_not_epi inferInstance

end MathlibExtTest.NonflatHeterogeneousJointCoefficient
