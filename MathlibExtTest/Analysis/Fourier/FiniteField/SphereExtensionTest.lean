/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import MathlibExt.Analysis.Fourier.FiniteField.SphereExtension

/-! Client tests for the finite-field sphere extension estimate. -/

open scoped BigOperators ENNReal
open FiniteField

private theorem primitive_two : IsPrimitiveRoot (2 : ZMod 3) (Fintype.card (ZMod 3) - 1) := by
  rw [ZMod.card, show 3 - 1 = 2 by decide, show (2 : ZMod 3) = -1 by decide]
  exact IsPrimitiveRoot.neg_one 3 (by decide)

private theorem stdAddChar_three_ne_one : (ZMod.stdAddChar (N := 3)) ≠ 1 := by
  intro h
  exact ZMod.isPrimitive_stdAddChar 3 (a := 1) one_ne_zero (by rw [AddChar.mulShift_one, h])

private def spherePoint : Fin 5 → ZMod 3 := ![1, 1, 0, 0, 0]

private theorem spherePoint_mem : spherePoint ∈ spherePoints 5 (2 : ZMod 3) :=
  mem_spherePoints.mpr (by decide)

-- Use the headline at its smallest allowed dimension, with a realizable primitive radius
-- and nontrivial character. The same constant bounds every input function.
private theorem estimate_zmod_three : ∃ C : ℝ, 0 < C ∧ ∀ f : (Fin 5 → ZMod 3) → ℂ,
    ‖WithLp.toLp (4 : ℝ≥0∞) (sphereExtension 2 ZMod.stdAddChar f)‖ ≤
      C * sphereLpNorm 2 (20 / 13) f := by
  obtain ⟨C, hC, h⟩ := sphere_extension_estimate.{0} 1 (by decide)
  refine ⟨C, hC, fun f => ?_⟩
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have he := h (ZMod 3) hchar 2 primitive_two ZMod.stdAddChar stdAddChar_three_ne_one f
  norm_num at he
  exact he

-- The zero-frequency value on the constant-one function is one for a nonempty sphere.
private theorem extension_const_at_zero : sphereExtension 2 ZMod.stdAddChar (fun _ : Fin 5 → ZMod 3 => 1) 0 = 1 := by
  rw [sphereExtension_apply_zero]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  apply inv_mul_cancel₀
  exact_mod_cast Finset.card_ne_zero.mpr ⟨spherePoint, spherePoint_mem⟩

-- A singleton input at nonzero frequency checks the character phase and normalization.
private theorem extension_singleton_at_nonzero :
    sphereExtension 2 ZMod.stdAddChar (fun x => if x = spherePoint then 1 else 0)
      ![1, 0, 0, 0, 0] =
      ((spherePoints 5 (2 : ZMod 3)).card : ℂ)⁻¹ * ZMod.stdAddChar (1 : ZMod 3) := by
  simp only [sphereExtension, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', spherePoint_mem, ite_true]
  exact congrArg (fun a : ZMod 3 => ((spherePoints 5 (2 : ZMod 3)).card : ℂ)⁻¹ * ZMod.stdAddChar a)
    (by decide)

-- A change at an off-sphere point leaves the normalized norm unchanged.
private theorem lp_norm_ignores_off_sphere_value :
    sphereLpNorm 2 (20 / 13) (fun x : Fin 5 → ZMod 3 => if x = 0 then 7 else 1) =
      sphereLpNorm 2 (20 / 13) (fun _ : Fin 5 → ZMod 3 => 1) := by
  apply sphereLpNorm_congr
  intro x hx
  have hx0 : x ≠ 0 := by
    intro h
    have hz := mem_spherePoints.mp hx
    rw [h, zero_dotProduct] at hz
    exact (by decide : (0 : ZMod 3) ≠ 2) hz
  simp [hx0]

-- In dimension one the primitive radius 2 over ZMod 3 gives the empty sphere.
private theorem sphere_one_empty : spherePoints 1 (2 : ZMod 3) = ∅ := by decide

private theorem extension_empty :
    sphereExtension 2 ZMod.stdAddChar (fun _ : Fin 1 → ZMod 3 => 1) 0 = 0 := by
  rw [sphereExtension_apply_zero, show spherePoints 1 (2 : ZMod 3) = ∅ by decide]
  simp

private theorem lp_norm_empty : sphereLpNorm 2 2 (fun _ : Fin 1 → ZMod 3 => 1) = 0 := by
  simp [sphereLpNorm, show spherePoints 1 (2 : ZMod 3) = ∅ by decide]

-- In dimension one with radius one, the sphere has two points; at zero frequency the
-- extension of the constant-one function is one, and its `Lᵖ` norm is one.
private theorem spherePoints_one_card : (spherePoints 1 (1 : ZMod 3)).card = 2 := by decide

private theorem sphereExtension_one_zero :
    sphereExtension (1 : ZMod 3) ZMod.stdAddChar (fun _ => (1 : ℂ)) (0 : Fin 1 → ZMod 3) = 1 := by
  rw [sphereExtension_apply_zero]
  have hsum : ∑ x ∈ spherePoints 1 (1 : ZMod 3), (1 : ℂ) = 2 := by
    rw [Finset.sum_const, spherePoints_one_card]
    norm_num
  rw [hsum, spherePoints_one_card]
  norm_num

private theorem sphereLpNorm_one_const (p : ℝ) :
    sphereLpNorm (1 : ZMod 3) p (fun _ : Fin 1 → ZMod 3 => (1 : ℂ)) = 1 := by
  unfold sphereLpNorm
  rw [spherePoints_one_card]
  have hsum : ∑ x ∈ spherePoints 1 (1 : ZMod 3), ‖(1 : ℂ)‖ ^ p = 2 := by
    rw [Finset.sum_const, spherePoints_one_card]
    norm_num
  rw [hsum]
  norm_num [Real.one_rpow]

-- On an empty sphere the extension vanishes at every frequency.
private theorem sphereExtension_empty (m : Fin 1 → ZMod 3) :
    sphereExtension (2 : ZMod 3) ZMod.stdAddChar (fun _ => (1 : ℂ)) m = 0 := by
  have hcard : (spherePoints 1 (2 : ZMod 3)).card = 0 := by decide
  have hempty : spherePoints 1 (2 : ZMod 3) = ∅ := Finset.card_eq_zero.mp hcard
  simp [sphereExtension, hempty]
