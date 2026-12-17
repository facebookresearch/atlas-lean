/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.EquivalentNorms
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for equivalent norms

A norm is equivalent to itself and to its positive multiples; on `Fin 2 → ℝ` the supremum norm
and the sum of the absolute values of the coordinates are equivalent; the relation is symmetric;
and on `ℝ` the absolute value is not equivalent to the square.
-/

open MathlibExt.Analysis.Normed

-- A norm is equivalent to itself, with both constants `1`.
example {E : Type*} [SeminormedAddCommGroup E] :
    EquivalentNorms (fun x : E => ‖x‖) (fun x => ‖x‖) :=
  ⟨1, one_pos, 1, one_pos, fun _ => by simp⟩

-- A norm is equivalent to twice itself, with both constants `2`.
example {E : Type*} [SeminormedAddCommGroup E] :
    EquivalentNorms (fun x : E => ‖x‖) (fun x => 2 * ‖x‖) :=
  ⟨2, two_pos, 2, two_pos, fun _ => ⟨le_rfl, le_rfl⟩⟩

-- On `Fin 2 → ℝ`, the supremum norm `‖x‖` and the sum `|x 0| + |x 1|` are equivalent:
-- `‖x‖ ≤ |x 0| + |x 1| ≤ 2 ‖x‖`.
example : EquivalentNorms (fun x : Fin 2 → ℝ => ‖x‖) (fun x => |x 0| + |x 1|) := by
  refine ⟨1, one_pos, 2, two_pos, fun x => ⟨?_, ?_⟩⟩
  · rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  · have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
    have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
    linarith

-- The relation is symmetric: the constants `c` and `C` become `C⁻¹` and `c⁻¹`.
example {X : Type*} (n₁ n₂ : X → ℝ) (h : EquivalentNorms n₁ n₂) : EquivalentNorms n₂ n₁ := by
  obtain ⟨c, hc, C, hC, hx⟩ := h
  refine ⟨C⁻¹, inv_pos.2 hC, c⁻¹, inv_pos.2 hc, fun x => ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hC]
    exact (hx x).2
  · rw [le_inv_mul_iff₀ hc]
    exact (hx x).1

-- On `ℝ`, the absolute value and the square are not equivalent: at `x = C + 1` the square exceeds
-- `C |x|`.
example : ¬ EquivalentNorms (fun x : ℝ => |x|) (fun x => x ^ 2) := by
  rintro ⟨c, hc, C, hC, hx⟩
  have h : (C + 1) ^ 2 ≤ C * |C + 1| := (hx (C + 1)).2
  rw [abs_of_pos (by linarith)] at h
  nlinarith
