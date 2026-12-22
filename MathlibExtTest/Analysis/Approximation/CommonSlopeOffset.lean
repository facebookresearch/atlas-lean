/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.CommonSlopeOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Approximation

open MathlibExt.Analysis.Approximation

private def bit (b : Bool) : ℝ := if b then 1 else 0

-- The four corners have response x*z. Deleting any one makes exact fitting possible.
example (missing : Bool × Bool) :
    ∃ (a : ℝ) (g : ℝ → ℝ), LipschitzWith 1 g ∧ ∀ i j : Bool, (i, j) ≠ missing →
      a * bit i + g (bit j) = bit i * bit j := by
  have shift : LipschitzWith 1 (fun z : ℝ => z - 1) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simp [Real.dist_eq]
  have const : LipschitzWith 1 (fun _ : ℝ => (0 : ℝ)) := (LipschitzWith.const _).weaken zero_le
  rcases missing with ⟨_ | _, _ | _⟩
  · refine ⟨1, _, shift, ?_⟩
    intro i j; cases i <;> cases j <;> norm_num [bit]
  · refine ⟨0, id, LipschitzWith.id, ?_⟩
    intro i j; cases i <;> cases j <;> norm_num [bit]
  · refine ⟨1, _, const, ?_⟩
    intro i j; cases i <;> cases j <;> norm_num [bit]
  · refine ⟨0, _, const, ?_⟩
    intro i j; cases i <;> cases j <;> norm_num [bit]

-- All four require uniform error at least 1/4, attained with slope 1/2.
example (R : ℝ) :
    (∃ (a : ℝ) (g : ℝ → ℝ), LipschitzWith 1 g ∧ ∀ i j : Bool,
      |a * bit i + g (bit j) - bit i * bit j| ≤ R) ↔ 1 / 4 ≤ R := by
  constructor
  · rintro ⟨a, g, _, h⟩
    have h00 := (abs_le.mp (h false false)).1
    have h01 := (abs_le.mp (h false true)).2
    have h10 := (abs_le.mp (h true false)).2
    have h11 := (abs_le.mp (h true true)).1
    norm_num [bit] at h00 h01 h10 h11
    linarith
  · intro h
    refine ⟨1 / 2, fun z => z / 2 - 1 / 4, LipschitzWith.of_le_add_mul _ ?_, ?_⟩
    · intro u v
      rw [Real.dist_eq]
      norm_num
      linarith [le_abs_self (u - v), abs_nonneg (u - v)]
    · intro i j
      cases i <;> cases j <;> norm_num [bit] <;> linarith

-- At coincident real inputs the slope cannot compensate for too steep an offset.
example (a : ℝ) : ¬∃ g : ℝ → ℝ, LipschitzWith 1 g ∧ ∀ i : Bool,
    2 * bit i ≤ a * 5 + g (bit i) ∧ a * 5 + g (bit i) ≤ 2 * bit i := by
  rw [exists_lipschitz_offset_iff (fun _ => 5) bit (fun i => 2 * bit i) (fun i => 2 * bit i) 1 a]
  intro h
  have ht := h true false
  norm_num [bit, Real.dist_eq] at ht

end MathlibExtTest.Analysis.Approximation
