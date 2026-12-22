/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.AffineOrbitTracking
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The affine fixed point and sharp two-step tracking examples -/

open Set Function Real
open scoped NNReal

namespace AffineOrbitTrackingTest

-- Lebl I v6.3, §7.6, Exercise 7.6.4(a,b), p. 299. The unique fixed point is found by directly
-- solving its scalar equation; no completeness argument is needed.
example {k : ℝ} (hk : 0 < k) (h1 : k < 1) (b : ℝ) :
    ContractingWith (⟨k, hk.le⟩ : ℝ≥0) (fun t : ℝ ↦ k * t + b) ∧
      IsFixedPt (fun t : ℝ ↦ k * t + b) (b / (1 - k)) ∧
      ∀ x : ℝ, IsFixedPt (fun t : ℝ ↦ k * t + b) x → x = b / (1 - k) := by
  refine ⟨⟨h1, LipschitzWith.of_dist_le_mul (fun x y ↦ ?_)⟩, ?_, ?_⟩
  · change dist (k * x + b) (k * y + b) ≤ k * dist x y
    simp [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hk]
  · change k * (b / (1 - k)) + b = b / (1 - k)
    nlinarith only [div_mul_cancel₀ b (sub_pos.mpr h1).ne']
  · intro x hx
    change k * x + b = x at hx
    apply (eq_div_iff (sub_pos.mpr h1).ne').mpr
    linarith

-- With two steps and k=1/2, one unit of allowed defect gives sharp worst error 6/5, even
-- with a nonzero offset. The number is smaller than the fixed-start bound 3/2.
example : IsLeast {R : ℝ | ∀ u : ℕ → ℝ, (∀ i < 2, |u (i + 1) - (1 / 2 * u i + 3)| ≤ 1) →
    ∃ x : ℝ, ∀ n ≤ 2, |u n - (fun y : ℝ ↦ 1 / 2 * y + 3)^[n] x| ≤ R} (6 / 5) := by
  convert isLeast_affine_orbit_tracking_error (k := 1 / 2) (δ := 1) (by norm_num) (by norm_num)
    (by norm_num) 3 2 using 1
  norm_num

-- The worst trace at offset zero is constant at 2; starting at 16/5 balances the first and
-- last discrepancies. No smaller radius tracks it.
example : (∀ n ≤ 2, |(2 : ℝ) - (fun y : ℝ ↦ 1 / 2 * y + 0)^[n] (16 / 5)| ≤ 6 / 5) ∧
    ∀ R < (6 / 5 : ℝ), ¬ ∃ x : ℝ, ∀ n ≤ 2, |2 - (fun y : ℝ ↦ 1 / 2 * y + 0)^[n] x| ≤ R := by
  constructor
  · intro n hn; interval_cases n <;> norm_num [iterate_succ_apply']
  · intro R hR h
    have h02 := (affine_orbit_tracking_iff (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num)
      0 2 (fun _ ↦ 2) R).mp h 0 2 (by decide)
    norm_num [iterate_succ_apply'] at h02
    linarith

-- Testing only adjacent observations would accept R=1 for this trace, which fails the
-- two-step consistency inequality.
example : (∀ i < 2, |(2 : ℝ) - (1 / 2 * 2 + 0)| ≤ 1 * (1 + 1 / 2)) ∧
    ¬ ∃ x : ℝ, ∀ n ≤ 2, |2 - (fun y : ℝ ↦ 1 / 2 * y + 0)^[n] x| ≤ 1 := by
  refine ⟨by norm_num, fun h ↦ ?_⟩
  have h02 := (affine_orbit_tracking_iff (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num)
    0 2 (fun _ ↦ 2) 1).mp h 0 2 (by decide)
  norm_num [iterate_succ_apply'] at h02

-- At horizon zero there is no constraint on a step, and no positive error is required.
example (b : ℝ) : IsLeast {R : ℝ | ∀ u : ℕ → ℝ,
    (∀ i < 0, |u (i + 1) - (1 / 2 * u i + b)| ≤ 3) →
      ∃ x : ℝ, ∀ n ≤ 0, |u n - (fun y : ℝ ↦ 1 / 2 * y + b)^[n] x| ≤ R} 0 := by
  simpa using isLeast_affine_orbit_tracking_error (k := 1 / 2) (δ := 3) (by norm_num)
    (by norm_num) (by norm_num) b 0

end AffineOrbitTrackingTest
