/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TestingQuantileSecondOrder

open InformationTheory Filter Real Set Finset
open scoped Topology

-- Identical one-atom laws have a jump, not a continuous limiting CDF.
-- The quantile transfer still yields a zero square-root-order correction.
example : let β := sInf {b : ℝ | ∃ f : Unit → ℝ, (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      (1/2 : ℝ) ≤ f () ∧ f () = b}
    Tendsto (fun n : ℕ => -log β/sqrt n) atTop (𝓝 0) := by
  let F := fun x : ℝ => if x<0 then (0:ℝ) else 1
  have cross : (∀ x < 0, F x < 1/2) ∧ (∀ x > 0, 1/2 < F x) := by
    constructor
    · intro x hx;norm_num [F,hx]
    · intro x hx;norm_num [F,not_lt.mpr (le_of_lt hx)]
  have cdf (u : ℝ) : Tendsto (fun n : ℕ => ∑ _x : Unit, if log ((1:ℝ)/1) ≤
      n*(0:ℝ)+sqrt n*u then (1:ℝ) else 0) atTop (𝓝 (F u)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have pos := sqrt_pos.mpr (Nat.cast_pos.mpr hn : 0<(n:ℝ))
    by_cases hu : u < 0
    · simp [F,hu,not_le.mpr (mul_neg_of_pos_of_neg pos hu)]
    · simp [F,hu,mul_nonneg pos.le (le_of_not_gt hu)]
  have h := (testing_quantile_second_order (fun _ => Unit) (fun _ _ => 1)
    (fun _ _ => 1) (by simp) (by simp) (by simp) (by simp) 0 (1/2) 0
    (by constructor <;> norm_num) F cross cdf).2
  norm_num at h ⊢
  exact h
