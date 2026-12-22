/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.DirectedIntervalFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Approximation

open MathlibExt.Analysis.Approximation

-- Moving left costs nothing, so admissible fits are nondecreasing.
private noncomputable def cost (x y : ℝ) := max 0 (y - x)

private theorem triangle (x y z : ℝ) : cost x z ≤ cost x y + cost y z := by
  unfold cost
  apply max_le
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · linarith [le_max_right (0 : ℝ) (y - x), le_max_right (0 : ℝ) (z - y)]

-- A lower reading of 7 at zero and an upper reading of 1 at two are inconsistent.
-- With rates 1 and 2 the least radius is 2, using the cost from two back to zero.
example : IsLeast {t : ℝ | 0 ≤ t ∧ ∃ f : ℝ → ℝ,
    (∀ x y, f y ≤ f x + cost x y) ∧ 7 - t ≤ f 0 ∧ f 2 ≤ 1 + t * 2} 2 := by
  have h := isLeast_directed_fit_radius cost (fun _ : Unit => 0) (fun _ : Unit => 2)
    (fun _ => 7) (fun _ => 1) (fun _ => 1) (fun _ => 2)
    (by simp [cost]) triangle (by norm_num) (by
      refine ⟨2, ?_⟩
      rintro _ ⟨ij, rfl⟩
      norm_num [cost])
  norm_num [cost, ciSup_const] at h
  simpa [cost] using h

-- At that radius, every fit agrees at the two sites.
example (f : ℝ → ℝ) (hf : ∀ x y, f y ≤ f x + cost x y) (h₀ : 5 ≤ f 0) (h₂ : f 2 ≤ 5) :
    f 0 = 5 ∧ f 2 = 5 := by
  have h := hf 2 0
  norm_num [cost] at h
  constructor <;> linarith

end MathlibExtTest.Analysis.Approximation
