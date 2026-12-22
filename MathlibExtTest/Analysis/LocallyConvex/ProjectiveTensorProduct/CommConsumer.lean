/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Analysis.LocallyConvex.ProjectiveTensorProduct.Comm
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Projective commutation with general topologies and nonunital factors

The completion contracts quantify over the original module topologies, without
norm, completeness or separation assumptions on either factor. They use the
public projective uniformity and module factories and the actual inverse.

The algebraic case uses the nonunital real subalgebra of two-by-two matrices
with bottom row zero. Its two matrix units do not commute and it has no right
identity. A tensor product and its reverse are detected as one and zero, so
multiplication order matters independently in the two factors.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped TensorProduct BigOperators

namespace ProjectiveCommConsumer

universe uK uE uF uR

section OriginalModuleTopologies

variable (𝕜 : Type uK) [NontriviallyNormedField 𝕜]
variable (E : Type uE) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable (F : Type uF) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

local instance : UniformSpace (E ⊗[𝕜] F) :=
  TensorProduct.Projective.uniformSpace 𝕜 E F
local instance : TopologicalSpace (E ⊗[𝕜] F) :=
  (TensorProduct.Projective.uniformSpace 𝕜 E F).toTopologicalSpace
local instance : UniformSpace (F ⊗[𝕜] E) :=
  TensorProduct.Projective.uniformSpace 𝕜 F E
local instance : TopologicalSpace (F ⊗[𝕜] E) :=
  (TensorProduct.Projective.uniformSpace 𝕜 F E).toTopologicalSpace
local instance : AddCommGroup (TensorProduct.Projective.Completion 𝕜 E F) :=
  TensorProduct.Projective.completionAddCommGroup 𝕜 E F
local instance : Module 𝕜 (TensorProduct.Projective.Completion 𝕜 E F) :=
  TensorProduct.Projective.completionModule 𝕜 E F
local instance : AddCommGroup (TensorProduct.Projective.Completion 𝕜 F E) :=
  TensorProduct.Projective.completionAddCommGroup 𝕜 F E
local instance : Module 𝕜 (TensorProduct.Projective.Completion 𝕜 F E) :=
  TensorProduct.Projective.completionModule 𝕜 F E

-- This type contract must remain available without extra assumptions on E or F.
example : TensorProduct.Projective.Completion 𝕜 E F ≃L[𝕜]
    TensorProduct.Projective.Completion 𝕜 F E :=
  TensorProduct.Projective.completionComm 𝕜 E F

example (a : E) (b : F) :
    TensorProduct.Projective.completionComm 𝕜 E F
        ((a ⊗ₜ[𝕜] b : E ⊗[𝕜] F) : TensorProduct.Projective.Completion 𝕜 E F) =
      ((b ⊗ₜ[𝕜] a : F ⊗[𝕜] E) : TensorProduct.Projective.Completion 𝕜 F E) ∧
    (TensorProduct.Projective.completionComm 𝕜 E F).symm
        ((b ⊗ₜ[𝕜] a : F ⊗[𝕜] E) : TensorProduct.Projective.Completion 𝕜 F E) =
      ((a ⊗ₜ[𝕜] b : E ⊗[𝕜] F) : TensorProduct.Projective.Completion 𝕜 E F) := by
  constructor
  · exact TensorProduct.Projective.completionComm_tmul 𝕜 E F a b
  · rw [TensorProduct.Projective.completionComm_symm_apply,
      TensorProduct.Projective.completionCommCLM_tmul]

-- The actual inverse works on every completed vector, including limits of tensors.
example (z : TensorProduct.Projective.Completion 𝕜 E F) :
    (TensorProduct.Projective.completionComm 𝕜 E F).symm
      (TensorProduct.Projective.completionComm 𝕜 E F z) = z :=
  (TensorProduct.Projective.completionComm 𝕜 E F).symm_apply_apply z

end OriginalModuleTopologies

-- Multiplicativity needs neither factor units nor factor commutativity/topologies.
example (R : Type uR) [CommSemiring R]
    (E : Type uE) [NonUnitalRing E] [Module R E]
    [IsScalarTower R E E] [SMulCommClass R E E]
    (F : Type uF) [NonUnitalRing F] [Module R F]
    [IsScalarTower R F F] [SMulCommClass R F F] (x y : E ⊗[R] F) :
    TensorProduct.comm R E F (x * y) =
      TensorProduct.comm R E F x * TensorProduct.comm R E F y :=
  TensorProduct.Projective.comm_mul R E F x y

section NonunitalMatrixFactors

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

private def topRow : NonUnitalSubalgebra ℝ Mat where
  carrier := {a | ∀ j, a 1 j = 0}
  zero_mem' := by intro j; rfl
  add_mem' := by
    intro a b ha hb j
    change a 1 j + b 1 j = 0
    rw [ha j, hb j, zero_add]
  mul_mem' := by
    intro a b ha hb j
    change (Fin 2 → Fin 2 → ℝ) at a b
    change ∑ k : Fin 2, a 1 k * b k j = 0
    apply Finset.sum_eq_zero
    intro k _
    rw [ha k, zero_mul]
  smul_mem' := by
    intro r a ha j
    change r * a 1 j = 0
    rw [ha j, mul_zero]

private abbrev Row := ↥topRow

private def u : Row := ⟨!![1, 0; 0, 0], by intro j; fin_cases j <;> rfl⟩
private def v : Row := ⟨!![0, 1; 0, 0], by intro j; fin_cases j <;> rfl⟩

private theorem uu : u * u = u := by
  apply Subtype.ext
  change (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![1, 0; 0, 0] = !![1, 0; 0, 0]
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem uv : u * v = v := by
  apply Subtype.ext
  change (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![0, 1; 0, 0] = !![0, 1; 0, 0]
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem vu : v * u = 0 := by
  apply Subtype.ext
  change (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![1, 0; 0, 0] = 0
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

-- The factor is genuinely noncommutative and has no right identity.
example : u * v ≠ v * u ∧ ¬ ∃ e : Row, ∀ a : Row, a * e = a := by
  constructor
  · rw [uv, vu]
    intro h
    have h01 := congrArg (fun a : Row => (a : Mat) 0 1) h
    change (1 : ℝ) = 0 at h01
    exact one_ne_zero h01
  · rintro ⟨e, he⟩
    have hz : (e : Mat) 1 1 = 0 := e.property 1
    have h01 := congrArg (fun a : Row => (a : Mat) 0 1) (he v)
    change ((v : Mat) * (e : Mat)) 0 1 = 1 at h01
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h01
    change (0 : ℝ) * (e : Mat) 0 1 + 1 * (e : Mat) 1 1 = 1 at h01
    rw [zero_mul, one_mul, zero_add, hz] at h01
    exact zero_ne_one h01

private def entry (i j : Fin 2) : Row →ₗ[ℝ] ℝ :=
  (LinearMap.proj j).comp ((LinearMap.proj i).comp topRow.toSubmodule.subtype)

private def detector : Row ⊗[ℝ] Row →ₗ[ℝ] ℝ :=
  (TensorProduct.lid ℝ ℝ).toLinearMap.comp (TensorProduct.map (entry 0 0) (entry 0 1))

private theorem detector_tmul (a b : Row) :
    detector (a ⊗ₜ[ℝ] b) = (a : Mat) 0 0 * (b : Mat) 0 1 := by
  change TensorProduct.lid ℝ ℝ
    (TensorProduct.map (entry 0 0) (entry 0 1) (a ⊗ₜ[ℝ] b)) =
      (a : Mat) 0 0 * (b : Mat) 0 1
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  rfl

-- The public commutor preserves the ordered product; reversing it changes the value.
example :
    detector (TensorProduct.comm ℝ Row Row
      ((u ⊗ₜ[ℝ] (u + v)) * (v ⊗ₜ[ℝ] u))) = 1 ∧
    detector (TensorProduct.comm ℝ Row Row (v ⊗ₜ[ℝ] u) *
      TensorProduct.comm ℝ Row Row (u ⊗ₜ[ℝ] (u + v))) = 0 := by
  constructor
  · rw [TensorProduct.Projective.comm_mul, TensorProduct.comm_tmul,
      TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      add_mul, uu, vu, add_zero, uv, detector_tmul]
    norm_num [u, v]
  · rw [TensorProduct.comm_tmul, TensorProduct.comm_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, vu, TensorProduct.tmul_zero, map_zero]

end NonunitalMatrixFactors
end ProjectiveCommConsumer
