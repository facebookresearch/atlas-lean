/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.LipschitzCollision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Normed

open MathlibExt.Analysis.Normed
open scoped NNReal

-- At 0 and 4 the budgets are both ten. Pinning the perturbation to zero at 1 and 3
-- lowers the collision threshold from four to two. Both pins are needed to see this.
private noncomputable def budget (t : ℝ) : ℝ := if t = 1 ∨ t = 3 then 0 else 10

example (f : ℝ → ℝ) :
    (∃ g : ℝ → ℝ, LipschitzWith 1 g ∧ (∀ t, ‖g t‖ ≤ budget t) ∧ f 0 + g 0 = f 4 + g 4) ↔
      dist (f 0) (f 4) ≤ 2 := by
  have hb (t : ℝ) : 0 ≤ budget t := by unfold budget; split <;> norm_num
  rw [exists_lipschitz_collision_iff 1 budget hb f 0 4]
  constructor
  · intro h
    have h13 := h.2 1 3
    norm_num [budget, Real.dist_eq] at h13
    exact h13
  · intro h
    have near (u : ℝ) : 1 ≤ budget u + dist 0 u := by
      unfold budget
      split
      · next hu => rcases hu with rfl | rfl <;> norm_num [Real.dist_eq]
      · linarith [dist_nonneg (x := (0 : ℝ)) (y := u)]
    have far (v : ℝ) : 1 ≤ budget v + dist 4 v := by
      unfold budget
      split
      · next hv => rcases hv with rfl | rfl <;> norm_num [Real.dist_eq]
      · linarith [dist_nonneg (x := (4 : ℝ)) (y := v)]
    constructor
    · refine h.trans ?_
      norm_num [Real.dist_eq]
    · intro u v
      simp only [NNReal.coe_one, one_mul]
      linarith [near u, far v]

-- For a sufficiently large constant budget the direct bound alone is sharp,
-- with no completeness or dimension assumption on the target.
example {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : X) (z : E) :
    (∃ g : X → E, LipschitzWith 1 g ∧ (∀ t, ‖g t‖ ≤ ‖z‖) ∧ g x - g y = z) ↔
      ‖z‖ ≤ dist x y := by
  rw [exists_budgeted_difference_iff 1 (fun _ => ‖z‖) (fun _ => norm_nonneg _) x y z]
  simp only [NNReal.coe_one, one_mul]
  exact and_iff_left (fun u v => by
    linarith [norm_nonneg z, dist_nonneg (x := x) (y := u), dist_nonneg (x := y) (y := v)])

end MathlibExtTest.Analysis.Normed
