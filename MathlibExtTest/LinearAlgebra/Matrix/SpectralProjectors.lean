/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SpectralProjectors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Test two distinct eigenvalues, with a genuine length-two Jordan chain at the second. -/

namespace MathlibExtTest.LinearAlgebra.Matrix.SpectralProjectors

open MathlibExt.LinearAlgebra.SpectralProjectors

private abbrev V := ℚ × ℚ × ℚ

private def A : Module.End ℚ V where
  toFun x := (2 * x.1, 3 * x.2.1 + x.2.2, 3 * x.2.2)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' a x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change 2 * (a * x.1) = a * (2 * x.1)
      ring
    · change 3 * (a * x.2.1) + a * x.2.2 = a * (3 * x.2.1 + x.2.2)
      ring
    · change 3 * (a * x.2.2) = a * (3 * x.2.2)
      ring

private def μ : Bool → ℚ
  | false => 2
  | true => 3

private theorem μ_injective : Function.Injective μ := by
  intro i j h
  cases i <;> cases j
  · rfl
  · norm_num [μ] at h
  · norm_num [μ] at h
  · rfl

private def shift (a : ℚ) : Module.End ℚ V := A - a • 1

private theorem shift_apply (a : ℚ) (x : V) :
    shift a x = (2 * x.1 - a * x.1, 3 * x.2.1 + x.2.2 - a * x.2.1, 3 * x.2.2 - a * x.2.2) := rfl

private theorem left_mem (x : ℚ) : (x, 0, 0) ∈ A.maxGenEigenspace (μ false) := by
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨1, ?_⟩
  change (shift 2 ^ (1 : ℕ) : Module.End ℚ V) (x, 0, 0) = 0
  rw [pow_one, shift_apply]
  exact Prod.ext (sub_self _) (Prod.ext (by norm_num) (by norm_num))

private theorem shift_right (y z : ℚ) : shift 3 (0, y, z) = (0, z, 0) := by
  rw [shift_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · norm_num
  · change 3 * y + z - 3 * y = z
    ring
  · exact sub_self _

private theorem right_mem (y z : ℚ) : (0, y, z) ∈ A.maxGenEigenspace (μ true) := by
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨2, ?_⟩
  change (shift 3 ^ (2 : ℕ) : Module.End ℚ V) (0, y, z) = 0
  rw [pow_two, mul_apply_eq_comp, shift_right, shift_right]
  rfl

private theorem split : DirectSum.IsInternal (fun i ↦ A.maxGenEigenspace (μ i)) := by
  have hi : iSupIndep (fun i ↦ A.maxGenEigenspace (μ i)) :=
    A.independent_maxGenEigenspace.comp μ_injective
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ?_
  apply top_unique
  intro x _
  have hx₀ : (x.1, 0, 0) ∈ ⨆ i, A.maxGenEigenspace (μ i) :=
    (le_iSup (fun i ↦ A.maxGenEigenspace (μ i)) false) (left_mem x.1)
  have hx₁ : (0, x.2.1, x.2.2) ∈ ⨆ i, A.maxGenEigenspace (μ i) :=
    (le_iSup (fun i ↦ A.maxGenEigenspace (μ i)) true) (right_mem x.2.1 x.2.2)
  have e : ((x.1, 0, 0) : V) + (0, x.2.1, x.2.2) = x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  exact e ▸ (⨆ i, A.maxGenEigenspace (μ i)).add_mem hx₀ hx₁

private theorem project_left (x y z : ℚ) :
    projector A μ split false (x, y, z) = (x, 0, 0) := by
  have e : (x, y, z) = (x, 0, 0) + (0, y, z) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  rw [e, map_add, projector_eq_self_of_mem A μ split (left_mem x),
    projector_eq_zero_of_mem A μ split (by decide : true ≠ false) (right_mem y z), add_zero]

private theorem project_right (x y z : ℚ) :
    projector A μ split true (x, y, z) = (0, y, z) := by
  have e : (x, y, z) = (x, 0, 0) + (0, y, z) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  rw [e, map_add, projector_eq_zero_of_mem A μ split (by decide : false ≠ true) (left_mem x),
    projector_eq_self_of_mem A μ split (right_mem y z), zero_add]

example : projector A μ split false (5, 7, 11) = (5, 0, 0) := project_left 5 7 11

example : projector A μ split true (5, 7, 11) = (0, 7, 11) := project_right 5 7 11

private noncomputable def D : Module.End ℚ V := shift 3 * projector A μ split true

private theorem displacement (x y z : ℚ) : D (x, y, z) = (0, z, 0) := by
  rw [D, mul_apply_eq_comp, project_right, shift_right]

example : D (5, 7, 11) ≠ 0 := by
  rw [displacement]
  decide

example : (D ^ (2 : ℕ) : Module.End ℚ V) (5, 7, 11) = 0 := by
  rw [pow_two, mul_apply_eq_comp, displacement, displacement]
  rfl

end MathlibExtTest.LinearAlgebra.Matrix.SpectralProjectors
