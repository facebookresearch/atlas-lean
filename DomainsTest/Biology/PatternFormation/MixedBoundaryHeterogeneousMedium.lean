/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PatternFormation.MixedBoundaryHeterogeneousMedium

open Biology.HeterogeneousBoundaryLayer

-- At finite relaxation the activator need not equal R at the interface. A positive
-- displacement gives a strictly negative outward slope, and the inhibitor value is free.
example (b : ℝ) : ∃ u p v q : ℝ → ℝ, IsSteadyLayer 1 0 1 u p v q ∧
    u 0 = 1 ∧ p 0 < 0 ∧ v 0 = b ∧ q 0 = 0 := by
  have ht : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos _)
  obtain ⟨u, p, v, q, h, hu, hp, hv, hq⟩ :=
    (exists_steadyLayer_iff (k := 1) (R := 0) (L := 1) (a := 1) (b := b)
      (j := -Real.tanh 1) (d := 0) zero_lt_one zero_lt_one).2 (by simp)
  exact ⟨u, p, v, q, by simpa using h, hu, hp.trans_lt (neg_neg_of_pos ht), hv, hq⟩

-- A reflecting exterior cannot match a nonzero inhibitor slope, even when the
-- activator matches the relaxation level and has zero flux.
example (R b : ℝ) : ¬ ∃ u p v q : ℝ → ℝ, IsSteadyLayer 4 R 1 u p v q ∧
    u 0 = R ∧ p 0 = 0 ∧ v 0 = b ∧ q 0 = 1 := by
  have h := exists_steadyLayer_iff (k := 2) (R := R) (L := 1) (a := R) (b := b)
    (j := 0) (d := 1) (by norm_num) zero_lt_one
  norm_num at h
  rintro ⟨u, p, v, q, hs, hu, hp, hv, hq⟩
  exact h u p v q hs hu hp hv hq

-- At the outer wall the direct and reflected exponentials have equal weights.
example {u p v q : ℝ → ℝ} (h : IsSteadyLayer 1 0 1 u p v q) :
    u 1 = u 0 * (2 * Real.exp (-1)) / (1 + Real.exp (-2)) := by
  have hh : IsSteadyLayer ((1 : ℝ) ^ 2) 0 1 u p v q := by simpa using h
  have e := reflectedDecay zero_lt_one hh (Set.right_mem_Icc.mpr zero_le_one)
  norm_num [← two_mul] at e ⊢
  exact e
