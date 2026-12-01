/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.LetterFrequencyEquivalences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the equivalence of letter frequencies and position growth -/

open Filter Topology MetaMathlibExt

-- The period baa gives different frequencies to the two letters.
private def baa (i : ℕ) : Bool := decide (i % 3 ≠ 0)

private theorem baa_counts (m : ℕ) :
    letterCount baa false m = (m + 2) / 3 ∧ letterCount baa true m = 2 * m / 3 := by
  induction m with
  | zero => simp [letterCount_zero]
  | succ m ih =>
    rw [letterCount_succ baa false, letterCount_succ baa true, ih.1, ih.2]
    have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;> simp [baa, hr] <;> omega

-- The remainder after division by three contributes at most one to the count error.
private theorem tendsto_count_ratio (f : ℕ → ℕ) (k c : ℕ) (hc : c ≤ 2)
    (h : ∀ m, f m = (k * m + c) / 3) :
    Tendsto (fun m : ℕ => (f m : ℝ) / m) atTop (𝓝 ((k : ℝ) / 3)) := by
  have hsmall := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hbounds : ∀ᶠ m : ℕ in atTop,
      (k : ℝ) / 3 - 1 / m ≤ (f m : ℝ) / m ∧ (f m : ℝ) / m ≤ (k : ℝ) / 3 + 1 / m := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hdecomp := Nat.mod_add_div (k * m + c) 3
    rw [← h m] at hdecomp
    have hsum : (((k * m + c) % 3 : ℕ) : ℝ) + 3 * (f m : ℝ) = (k : ℝ) * m + c := by
      exact_mod_cast hdecomp
    have hrem : (((k * m + c) % 3 : ℕ) : ℝ) < 3 := by
      exact_mod_cast Nat.mod_lt (k * m + c) (by decide : 0 < 3)
    have hnonneg : 0 ≤ (((k * m + c) % 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc' : (c : ℝ) ≤ 2 := by exact_mod_cast hc
    have hc₀ : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    constructor
    · apply (le_div_iff₀ hm').2
      rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hm'.ne']
      linarith
    · apply (div_le_iff₀ hm').2
      rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hm'.ne']
      linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := (k : ℝ) / 3)).sub hsmall)
    (by simpa only [add_zero] using (tendsto_const_nhds (x := (k : ℝ) / 3)).add hsmall)
    (hbounds.mono fun _ hm => hm.1) (hbounds.mono fun _ hm => hm.2)

private theorem baa_false_frequency :
    Tendsto (fun m : ℕ => (letterCount baa false m : ℝ) / m) atTop (𝓝 (1 / 3)) := by
  simpa only [Nat.cast_one] using
    tendsto_count_ratio _ 1 2 (by decide) (fun m => by simpa only [one_mul] using (baa_counts m).1)

private theorem baa_true_frequency :
    Tendsto (fun m : ℕ => (letterCount baa true m : ℝ) / m) atTop (𝓝 (2 / 3)) :=
  tendsto_count_ratio _ 2 0 (by decide) (fun m => by simpa only [add_zero] using (baa_counts m).2)

-- Compute both position limits independently of Theorem 30 using the single-letter API.
example (hw : BothLettersInfinite baa) :
    Tendsto (fun n : ℕ => (letterPosition baa false n : ℝ) / n) atTop (𝓝 3) ∧
    Tendsto (fun n : ℕ => (letterPosition baa true n : ℝ) / n) atTop (𝓝 (3 / 2)) := by
  constructor
  · have h := ((tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).1
      (1 / 3) (by norm_num) (by norm_num)).mp baa_false_frequency
    norm_num at h ⊢
    exact h
  · have h := ((tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).1
      (2 / 3) (by norm_num) (by norm_num)).mp baa_true_frequency
    convert h using 2; norm_num

-- A client can pass from the frequency of b to the position growth of a.
example (hw : BothLettersInfinite baa) :
    Tendsto (fun n : ℕ => (letterPosition baa true n : ℝ) / n) atTop (𝓝 (3 / 2)) := by
  have h := ((letter_frequency_tfae hw (d := 1 / 3) (by norm_num) (by norm_num)).out 1 4).mp
    baa_false_frequency
  convert h using 2; norm_num
