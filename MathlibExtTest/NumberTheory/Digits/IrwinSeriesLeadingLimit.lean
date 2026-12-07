/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.NumberTheory.Digits.IrwinSeriesLeadingLimit

/-! # Tests for the limit of prefix-restricted Irwin sums -/

open Filter MeasureTheory MetaMathlibExt Set

-- The prefix «10» already contains one zero, so index 0 has sum zero, not just a finite sum.
private theorem digitCount_two_zero : digitCount 2 0 2 = 1 := by
  have h := digitCount_eq_count_add_of_digits_eq_append (d := 0) (n := 0)
    (b := 2) (m := 2) (L := [0, 1]) (by decide)
  simpa [digitCount_zero] using h

private theorem term_two_zero (m : ℕ) : leadingReciprocalTerm 2 0 0 2 m = 0 := by
  apply leadingReciprocalTerm_eq_zero_of_lt_digitCount (by decide) (by decide)
  simp [digitCount_two_zero]

example : HasSum (leadingReciprocalTerm 2 0 0 2) 0 :=
  hasSum_zero.congr_fun term_two_zero

-- Reindexing really removes the ineligible denominators: the restricted index type is empty.
example : leadingIrwinSum 2 0 0 2 = 0 := by
  let : IsEmpty (Function.support (leadingReciprocalTerm 2 0 0 2)) :=
    ⟨fun m => (Function.mem_support.mp m.property) (term_two_zero m)⟩
  rw [leadingIrwinSum_eq_tsum_support, tsum_empty]

-- At the first admissible index the sum is the integral against the index-0 measure.
example : HasSum (leadingReciprocalTerm 2 0 1 2)
    (∫ x in Ico (0 : ℝ) 1, ((2 : ℝ) + x)⁻¹ ∂irwinMeasure 2 0 0 (by decide)) := by
  simpa only [digitCount_two_zero, Nat.add_zero, Nat.cast_ofNat] using
    integral_eq_leadingReciprocal_hasSum 2 0 (by decide) (by decide) 2 0 (by decide)

-- The superlevel at height 2/5 is the first binary half-cell. Its exact mass is 1,
-- not 1/2: the limiting measure is scaled by the base.
example (k : ℕ) (hk : 1 ≤ k) :
    (irwinMeasure 2 0 k (by decide)).real
      (Ico (0 : ℝ) 1 ∩ {x | 2 / 5 < ((2 : ℝ) + x)⁻¹}) = 1 := by
  have hset : Ico (0 : ℝ) 1 ∩ {x | 2 / 5 < ((2 : ℝ) + x)⁻¹} = Ico 0 (1 / 2) := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      have h' := (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 2 / 5)
        (by linarith [hx.1] : 0 < 2 + x)).mp h
      norm_num at h'
      exact ⟨hx.1, by linarith⟩
    · intro hx
      refine ⟨⟨hx.1, by linarith [hx.2]⟩, ?_⟩
      apply (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 2 / 5)
        (by linarith [hx.1] : 0 < 2 + x)).mpr
      norm_num
      linarith [hx.2]
  rw [hset, measureReal_def]
  convert (irwinMeasure_interval_convergence 2 0 (by decide) (by decide)).1
    0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) 1
    ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ k hk using 1
  norm_num

-- Independently check the concrete limit constant as the integral over the shifted unit interval.
example : (∫ x : ℝ in 2..3, 2 * x⁻¹) = 2 * Real.log (3 / 2) := by
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) (by norm_num)]

example : Tendsto (fun k : ℕ => leadingIrwinSum 2 0 k 2) atTop
    (nhds (2 * Real.log (3 / 2))) := by
  convert (leadingIrwinSum_tendsto 2 0 (by decide) (by decide) 2 (by decide)).2 using 1
  norm_num
