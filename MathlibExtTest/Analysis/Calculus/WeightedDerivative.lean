/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.WeightedDerivative
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tests for strict descent and the three-piece alternative -/

open Set MathlibExt.Analysis.Calculus WantedExt.Biology.MarkerNoBounceRadiationWanted

-- Both boundary derivatives vanish, but the descent on the closed interval is strict.
example : StrictAntiOn (fun t : ℝ => t ^ 3 - 6 * t ^ 2 + 9 * t) (Icc 1 3) := by
  apply strictAntiOn_between_stationary _ (fun t => 3 * t ^ 2 - 12 * t + 9)
    (fun _ => 1) (fun _ => 1) (fun t => 6 * t - 12)
  · intro t _
    convert (((hasDerivAt_id' t).pow 3).sub (((hasDerivAt_id' t).pow 2).const_mul 6)).add
      ((hasDerivAt_id' t).const_mul 9) using 1
    ring
  · intro t _
    simp only [one_mul]
    convert ((((hasDerivAt_id' t).pow 2).const_mul 3).sub
      ((hasDerivAt_id' t).const_mul 12)).add_const 9 using 1
    ring
  · exact fun _ _ => zero_lt_one
  · exact fun _ _ => zero_lt_one
  · intro a _ b _ h
    linarith
  all_goals norm_num

-- A cubic with two genuine turns cannot be represented by either of the first
-- two alternatives. The values at 1, 3 and 4 force a final increasing interval.
example :
    let z := fun t : ℝ => t ^ 3 - 6 * t ^ 2 + 9 * t
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ StrictMonoOn z (Icc 0 a) ∧
      StrictAntiOn z (Icc a b) ∧ StrictMonoOn z (Ici b) := by
  intro z
  have dz (t : ℝ) (_ht : 0 < t) : HasDerivAt z (3 * t ^ 2 - 12 * t + 9) t := by
    convert (((hasDerivAt_id' t).pow 3).sub (((hasDerivAt_id' t).pow 2).const_mul 6)).add
      ((hasDerivAt_id' t).const_mul 9) using 1
    ring
  have dg (t : ℝ) (_ht : 0 < t) :
      HasDerivAt (fun r : ℝ => 1 * (3 * r ^ 2 - 12 * r + 9)) (1 * (6 * t - 12)) t := by
    simp only [one_mul]
    convert ((((hasDerivAt_id' t).pow 2).const_mul 3).sub
      ((hasDerivAt_id' t).const_mul 12)).add_const 9 using 1
    ring
  rcases shape_of_weighted_derivative z (fun t => 3 * t ^ 2 - 12 * t + 9)
      (fun _ => 1) (fun _ => 1) (fun t => 6 * t - 12) (by unfold z; fun_prop) dz dg
      (fun _ _ => zero_lt_one) (fun _ _ => zero_lt_one)
      (by intro a _ b _ lt; linarith) with rise | ⟨a, _, first, last⟩ | turns
  · have e := rise (show (1 : ℝ) ∈ Ici 0 by norm_num) (show (3 : ℝ) ∈ Ici 0 by norm_num)
      (by norm_num)
    norm_num [z] at e
  · rcases le_total a 3 with h | h
    · have e := last (show (3 : ℝ) ∈ Ici a from h) (show (4 : ℝ) ∈ Ici a by
        exact h.trans (by norm_num)) (by norm_num)
      norm_num [z] at e
    · have e := first (show (1 : ℝ) ∈ Icc 0 a from ⟨by norm_num, le_trans (by norm_num) h⟩)
        (show (3 : ℝ) ∈ Icc 0 a from ⟨by norm_num, h⟩) (by norm_num)
      norm_num [z] at e
  · exact turns
