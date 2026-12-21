/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Series.GeometricModeCancellation
import MathlibExt.Analysis.Analytic.ReciprocalQuadratic
import Mathlib.Tactic.NormNum

open Finset Filter Complex
open scoped Topology

-- Jiří Lebl, Basic Analysis II, v6.3, §11.3, Exercise 11.3.2(a,b), p. 161: an explicit real
-- power series at each real center, and radius one for the expansion at the origin.
example : let P (a : ℝ) :=
      FormalMultilinearSeries.ofScalars ℝ (fun n => ((-1)^n * ((a : ℂ) - I)⁻¹ ^ (n + 1)).im)
    (∀ a : ℝ, HasFPowerSeriesAt (fun x : ℝ => (1 + x ^ 2)⁻¹) (P a) a) ∧ (P 0).radius = 1 := by
  intro P
  have h (a : ℝ) := (Real.hasFPowerSeriesOnBall_inv_one_add_sq a).hasFPowerSeriesAt
  exact ⟨h, Real.radius_eq_one_of_hasFPowerSeriesAt_inv_one_add_sq (h 0)⟩

-- One growing mode and one decaying mode: convergence is equivalent to zero weight on the
-- growing one. With equal bases the implication would fail, since opposite weights cancel.
example (a b : ℝ) : Tendsto (fun n : ℕ => a * (2 : ℝ) ^ n + b * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) ↔
    a = 0 := by
  let c (i : Bool) : ℝ := if i then a else b
  let r (i : Bool) : ℝ := if i then 2 else 1 / 2
  have hr : Function.Injective r := by intro i j; cases i <;> cases j <;> norm_num [r]
  have he := univ.tendsto_sum_mul_pow_zero_iff c r hr.injOn
  simpa [c, r, Fintype.sum_bool, Bool.forall_bool, Real.norm_eq_abs,
    show (2 : ℝ)⁻¹ < 1 by norm_num] using he

example : Tendsto (fun n : ℕ => (2 : ℝ) ^ n + -1 * 2 ^ n) atTop (𝓝 0) := by simp

-- Two distinct oscillatory modes cancel on every odd index, but not in the limit.
example : (∀ k : ℕ, I ^ (2*k+1) + (-I) ^ (2*k+1) = 0) ∧
    ¬ Tendsto (fun n : ℕ => I ^ n + (-I) ^ n) atTop (𝓝 0) := by
  constructor
  · intro k; rw [(show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_pow]; simp
  · let r (j : Bool) := if j then I else -I
    have hn : I ≠ -I := by intro he; have := congrArg im he; norm_num at this
    have hi : Function.Injective r := by intro i j; cases i <;> cases j <;> simp [r, hn, hn.symm]
    intro ht
    have h := (univ.tendsto_sum_mul_pow_zero_iff (fun _ => (1 : ℂ)) r hi.injOn).mp
      (by simpa [Fintype.sum_bool, r] using ht) true (mem_univ _) one_ne_zero
    simp [r] at h

-- At a=1 an imaginary increment of i lies strictly inside the disk. This case is not
-- a real increment covered by the existing expansion theorem.
example : let d := ((1 : ℂ) - I)⁻¹
    Tendsto (fun N : ℕ => ∑ n ∈ range N, ((d * (-d) ^ n).im : ℂ) * I ^ n) atTop
      (𝓝 (1 + ((1 : ℂ) + I) ^ 2)⁻¹) := by
  apply (Complex.tendsto_reciprocal_quadratic_partial_iff 1 I _).mpr
  constructor
  · rw [norm_I, Real.lt_sqrt (by norm_num)]; norm_num
  · simp

-- At the same center, 1+i is a boundary increment, but 2+i is *not* a pole. Ordinary partial
-- sums still fail to converge there; it is not merely a failure of absolute summability.
example : let d := ((1 : ℂ) - I)⁻¹
    ¬ ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ range N,
      ((d * (-d) ^ n).im : ℂ) * (1 + I) ^ n) atTop (𝓝 L) := by
  rintro d ⟨L, h⟩
  have hn := ((Complex.tendsto_reciprocal_quadratic_partial_iff 1 (1 + I) L).mp h).1
  rw [norm_def, normSq_apply] at hn
  norm_num at hn
