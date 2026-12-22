/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.CommonAdaptedMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Dynamics

open MathlibExt.Dynamics

private noncomputable def action (a : Bool) (x : ℝ) : ℝ :=
  if a then 2 * max (-x) 0 else 1

private noncomputable def rate (a : Bool) : ℝ := if a then 1 / 2 else 0

-- The true map doubles some distances, but every two-letter word is constant.
-- A single metric realizes both target rates with sharp distortion four.
example : IsLeast {C : ℝ | ∃ m : MetricSpace ℝ,
    (∀ x y : ℝ, |x - y| ≤ m.dist x y ∧ m.dist x y ≤ C * |x - y|) ∧
    ∀ a x y, m.dist (action a x) (action a y) ≤ rate a * m.dist x y} 4 := by
  have hr (a : Bool) : 0 ≤ rate a := by cases a <;> norm_num [rate]
  have nonneg (w : List Bool) : 0 ≤ (w.map rate).prod := by
    induction w with
    | nil => exact zero_le_one
    | cons a w hw => exact mul_nonneg (hr a) hw
  have collapse (a b : Bool) (x y : ℝ) : action b (action a x) = action b (action a y) := by
    have pos (z : ℝ) : 0 ≤ action a z := by
      cases a
      · norm_num [action]
      · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_max_right _ _)
    cases b
    · rfl
    · change 2 * max (-action a x) 0 = 2 * max (-action a y) 0
      rw [max_eq_right (neg_nonpos.mpr (pos x)), max_eq_right (neg_nonpos.mpr (pos y))]
  constructor
  · have bound (w : List Bool) (x y : ℝ) :
        dist (w.foldl (fun z a => action a z) x) (w.foldl (fun z a => action a z) y) ≤
          (w.map rate).prod * (4 * |x - y|) := by
      match w with
      | [] =>
        simp only [List.foldl_nil, List.map_nil, List.prod_nil, one_mul, Real.dist_eq]
        linarith [abs_nonneg (x - y)]
      | [false] => simp [action, rate]
      | [true] =>
        have hm := abs_max_sub_max_le_abs (-x) (-y) 0
        rw [show -x - -y = -(x - y) by linarith, abs_neg] at hm
        norm_num [action, rate, Real.dist_eq, ← mul_sub, abs_mul]
        linarith
      | a :: b :: w =>
        rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons,
          collapse a b x y, dist_self]
        exact mul_nonneg (nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
    obtain ⟨m, cap, ⟨dom, step⟩, _⟩ :=
      (exists_least_adapted_metric_iff action rate hr (fun x y => 4 * |x - y|)).mpr bound
    refine ⟨m, fun x y => ⟨?_, cap x y⟩, step⟩
    simpa only [Real.dist_eq] using dom x y
  · rintro C ⟨m, h, step⟩
    have lo := (h 2 0).1
    have hi := (h (-1) 0).2
    have hd := step true (-1) 0
    norm_num [rate, action] at lo hi hd
    linarith

end MathlibExtTest.Dynamics
