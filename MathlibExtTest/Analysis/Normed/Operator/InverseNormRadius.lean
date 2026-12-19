/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.Operator.InverseNormRadius
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set InverseNormRadius

-- Starting at 2, halfway to the singular scalar 0 gives 1, whose inverse has norm 1.
example : ∃ B : ℝˣ, (B : ℝ) = 1 ∧ ‖(↑B⁻¹ : ℝ)‖ = 1 := by
  let A := Units.mk0 (2 : ℝ) (by norm_num)
  have ha : (A : ℝ) = 2 := rfl
  have hi : (↑A⁻¹ : ℝ) = 2⁻¹ := rfl
  obtain ⟨B, hB, hN⟩ := along_singular_segment (D := (2 : ℝ)) A
    (by simp [ha]) (by norm_num [hi]) (t := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨B, hB.trans (by norm_num [ha, smul_eq_mul]), hN.trans (by norm_num [hi])⟩

local notation "Op" => EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)

-- Radius zero is included; the identity is the only admissible operator.
example : IsGreatest {r : ℝ | ∃ B : Opˣ, ‖(1 : Op) - B‖ ≤ 0 ∧ ‖(↑B⁻¹ : Op)‖ = r} 1 := by
  simpa using isGreatest_inverse_norm (1 : Opˣ) (t := 0) le_rfl zero_lt_one

-- On the full open ball all operators are units, but a bound of 1000 still fails.
example : (∀ T : Op, ‖(1 : Op) - T‖ < 1 → IsUnit T) ∧
    ∃ B : Opˣ, ‖(1 : Op) - B‖ < 1 ∧ 1000 < ‖(↑B⁻¹ : Op)‖ := by
  obtain ⟨hu, hn⟩ := unbounded_inverse_norm (1 : Opˣ)
  obtain ⟨r, ⟨B, hB, rfl⟩, hgt⟩ := not_bddAbove_iff.mp hn 1000
  exact ⟨by simpa using hu, B, by simpa using hB, hgt⟩
