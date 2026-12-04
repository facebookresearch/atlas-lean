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

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem primitive_two : IsPrimitiveRoot (2 : ZMod 3) (Fintype.card (ZMod 3) - 1) := by
  rw [ZMod.card, show 3 - 1 = 2 by decide]
  constructor
  · decide
  · intro l hl
    have heven : Even l := by
      by_contra h
      obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.mp h
      have he : (2 : ZMod 3) ^ (2 * n + 1) = 2 := by
        rw [pow_succ, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]
      exact (by decide : (2 : ZMod 3) ≠ 1) (he.symm.trans hl)
    exact even_iff_two_dvd.mp heven

private theorem stdAddChar_three_ne_one : (ZMod.stdAddChar (N := 3)) ≠ 1 := by
  intro h
  have he : ZMod.stdAddChar (1 : ZMod 3) = ZMod.stdAddChar (0 : ZMod 3) := by simp [h]
  exact (by decide : (1 : ZMod 3) ≠ 0) (ZMod.injective_stdAddChar he)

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
