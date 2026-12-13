/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.BinaryWordPositionLimits
import MathlibExt.Combinatorics.Words.FibonacciDeletion
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Finite, balanced, and infinite position slopes -/

namespace MathlibExtTest.BinaryWordPositionLimits

open MetaMathlibExt Filter Topology

-- The Fibonacci word has relative position exactly n. The two radicals must occur
-- in the right order: b is the less frequent letter and has the larger mean position.
example :
    let w := fun i => !fibInf i
    Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 ((3 + Real.sqrt 5) / 2)) ∧
      Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop
        (𝓝 ((1 + Real.sqrt 5) / 2)) := by
  intro w
  have slope : Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [fibonacciWord_letterPosition_diff.2.2 n hn, Int.cast_natCast, div_self (by positivity)]
  obtain ⟨p, q⟩ :=
    (relativePosition_letterPosition_mean_values bothLettersInfinite_fibonacci).2.2.2.1
    1 (EReal.tendsto_coe.mpr slope)
  simpa only [one_pow, show (4 : ℝ) + 1 = 5 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num] using And.intro (EReal.tendsto_coe.mp p)
      (EReal.tendsto_coe.mp q)

-- Every sequence of ab/ba pairs has slope zero, even when the relative position oscillates.
example (w : ℕ → Bool) (pairs : ∀ i, w (2 * i) ≠ w (2 * i + 1)) :
    ∀ b, Tendsto (fun n : ℕ => (letterPosition w b n : ℝ) / n) atTop (𝓝 2) := by
  have hw : BothLettersInfinite w := by
    apply bothLettersInfinite_iff.mpr; intro b
    apply Set.infinite_of_forall_exists_gt; intro N
    rcases eq_or_ne (w (2 * (N + 1))) b with h | h
    · exact ⟨2 * (N + 1), h, by omega⟩
    · refine ⟨2 * (N + 1) + 1, ?_, by omega⟩
      have ne := pairs (N + 1)
      change w (2 * (N + 1) + 1) = b
      cases b <;> cases a : w (2 * (N + 1)) <;> cases c : w (2 * (N + 1) + 1) <;> simp_all
  have one := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have slope : Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using one.neg) one
    all_goals filter_upwards [eventually_ge_atTop 1] with n hn
    all_goals
      rw [relativePosition_of_dimers pairs n hn]
      split <;> simp [div_eq_mul_inv]
  obtain ⟨p, q⟩ := (relativePosition_letterPosition_mean_values hw).2.2.2.1 0
    (EReal.tendsto_coe.mpr slope)
  intro b; cases b
  · norm_num at p; exact EReal.tendsto_coe.mp p
  · norm_num at q; exact EReal.tendsto_coe.mp q

-- Starting with just the sparse letter's position limit also determines the dense letter's mean.
private theorem dense_of_sparse (w : ℕ → Bool) (hw : BothLettersInfinite w)
    (h : Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop atTop) :
    Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 1) := by
  obtain ⟨rb, ra, reciprocal, _⟩ := relativePosition_letterPosition_mean_values hw
  have p := EReal.tendsto_coe_nhds_top_iff.mpr h
  obtain ⟨q, hq⟩ := ra.mp (rb.mpr ⟨⊤, p⟩)
  have eq := reciprocal ⊤ q p hq
  simp only [EReal.inv_top, zero_add] at eq
  have q1 : q = 1 := by
    cases q using EReal.rec with
    | bot => simp at eq
    | top => simp at eq
    | coe a =>
      rw [← EReal.coe_inv, ← EReal.coe_one] at eq
      have ha : a⁻¹ = 1 := by simpa using congrArg EReal.toReal eq
      rw [inv_eq_one.mp ha, EReal.coe_one]
  subst q; exact EReal.tendsto_coe.mp hq


-- The sparse letter occurs at the squares. This realizes an infinite endpoint rather than
-- assuming a divergent sequence of normalized positions.
open scoped Classical in
private noncomputable def squareWord (i : ℕ) : Bool := decide (¬ ∃ k : ℕ, k ^ 2 = i)

private theorem square_letters : BothLettersInfinite squareWord := by
  apply bothLettersInfinite_iff.mpr; intro b
  apply Set.infinite_of_forall_exists_gt; intro N
  cases b with
  | false =>
    refine ⟨(N + 1)^2, ?_, by nlinarith⟩
    change squareWord _ = false; simp [squareWord]
  | true =>
    refine ⟨(N + 1)^2 + 1, ?_, by nlinarith⟩
    change squareWord _ = true; simp only [squareWord, decide_eq_true_eq]; rintro ⟨m, eq⟩
    rcases le_or_gt m (N + 1) with small | large
    · have := Nat.pow_le_pow_left small 2; omega
    · have := Nat.pow_le_pow_left (show N + 2 ≤ m by omega) 2; nlinarith

private theorem sparse_position (n : ℕ) : letterPosition squareWord false (n + 1) = n ^ 2 := by
  have inf := bothLettersInfinite_iff.mp square_letters false
  have same : Set.range (Nat.nth (fun i => squareWord i = false)) =
      Set.range (fun k : ℕ => k ^ 2) := by
    rw [Nat.range_nth_of_infinite inf]; ext x; simp [squareWord, Set.mem_range]
  have mono : StrictMono (fun k : ℕ => k ^ 2) := fun _ _ h => Nat.pow_lt_pow_left h (by decide)
  rw [letterPosition_succ]
  exact congrFun (((Nat.nth_strictMono inf).range_inj_of_wellFoundedLT mono).mp same) n

example : Tendsto (fun n : ℕ => (letterPosition squareWord false n : ℝ) / n) atTop atTop ∧
    Tendsto (fun n : ℕ => (letterPosition squareWord true n : ℝ) / n) atTop (𝓝 1) := by
  have sparse : Tendsto (fun n : ℕ => (letterPosition squareWord false n : ℝ) / n) atTop atTop := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have lower : Tendsto (fun n : ℕ => (n : ℝ) + (-1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    apply tendsto_atTop_mono _ lower; intro n
    rw [sparse_position]; push_cast; apply (le_div_iff₀ (by positivity)).mpr; nlinarith
  exact ⟨sparse, dense_of_sparse squareWord square_letters sparse⟩

end MathlibExtTest.BinaryWordPositionLimits
