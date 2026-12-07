/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.HockeyStick

/-!
# Tests for differential privacy as a hockey-stick divergence bound

* Randomized response on one bit, which reports its input with probability `3/4` and the other
  bit with probability `1/4`. Between different inputs its hockey-stick divergence at the factor
  `2` is `1/4`, and the supremum over events is attained at the set of outcomes where the first
  law exceeds twice the second. For every pair of inputs it is `(log 2, 1/4)`-differentially
  private but not `(log 2, δ)`-differentially private for any `δ < 1/4`, and it is
  `(log 3, 0)`- but not `(log 2, 0)`-differentially private.
* The mechanism that releases its input, `b ↦ dirac b`, has divergence `1` between different
  inputs at every factor: for the relation `≠` it is `(ε, δ)`-differentially private exactly when
  `1 ≤ δ`.
-/

@[expose] public section

namespace Cslib.Crypto.PrivacyTests.HockeyStick

open MeasureTheory Cslib.Crypto.Privacy
open scoped ENNReal

/-- Randomized response on one bit: report the input with probability `3/4` and the other bit with
probability `1/4`. -/
noncomputable def randomizedResponse (b : Bool) : Measure Bool :=
  ENNReal.ofReal (3 / 4) • Measure.dirac b + ENNReal.ofReal (1 / 4) • Measure.dirac (!b)

theorem randomizedResponse_singleton (b r : Bool) :
    randomizedResponse b {r} =
      if r = b then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4) := by
  cases b <;> cases r <;> simp [randomizedResponse]

instance (b : Bool) : IsProbabilityMeasure (randomizedResponse b) := by
  constructor
  simp only [randomizedResponse, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem excess_three_quarters :
    ENNReal.ofReal (3 / 4) - ENNReal.ofReal 2 * ENNReal.ofReal (1 / 4) =
      ENNReal.ofReal (1 / 4) := by
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

theorem excess_one_quarter :
    ENNReal.ofReal (1 / 4) - ENNReal.ofReal 2 * ENNReal.ofReal (3 / 4) = 0 := by
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal (by norm_num))

theorem excess_self (a : ℝ≥0∞) : a - ENNReal.ofReal 2 * a = 0 :=
  tsub_eq_zero_of_le (le_mul_of_one_le_left zero_le (by simp))

/-- The hockey-stick divergence of randomized response at the factor `2`: `0` between equal inputs
and `1/4` between different ones. -/
theorem tsum_randomizedResponse (x y : Bool) :
    ∑' r, (randomizedResponse x {r} - ENNReal.ofReal 2 * randomizedResponse y {r}) =
      if x = y then 0 else ENNReal.ofReal (1 / 4) := by
  rw [tsum_fintype, Fintype.sum_bool]
  cases x <;> cases y <;>
    simp only [randomizedResponse_singleton, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
      excess_three_quarters, excess_one_quarter, excess_self, add_zero, zero_add]

/-- The supremum over events of the excess of one randomized-response law over twice the other is
`1/4`, and randomized response is `(log 2, 1/4)`-differentially private for every pair of inputs:
the first two clauses of `hockeyStick_characterization` together. -/
example :
    ⨆ S : Set Bool, (randomizedResponse true S - ENNReal.ofReal 2 * randomizedResponse false S) =
        ENNReal.ofReal (1 / 4) ∧
      DifferentiallyPrivate (fun _ _ ↦ True) randomizedResponse (Real.log 2)
        (ENNReal.ofReal (1 / 4)) := by
  obtain ⟨hsup, hdp⟩ := hockeyStick_characterization (Ω := Bool)
  refine ⟨?_, ?_⟩
  · rw [hsup _ _ 2 one_le_two, tsum_randomizedResponse]
    rfl
  · rw [(hdp _ randomizedResponse _).1, Real.exp_log two_pos]
    intro x y _
    rw [tsum_randomizedResponse]
    split_ifs
    · exact zero_le
    · exact le_rfl

/-- The supremum is attained at the event where the first law exceeds twice the second. -/
example :
    randomizedResponse true {r | ENNReal.ofReal 2 * randomizedResponse false {r} <
        randomizedResponse true {r}} -
      ENNReal.ofReal 2 * randomizedResponse false {r | ENNReal.ofReal 2 *
        randomizedResponse false {r} < randomizedResponse true {r}} =
    ENNReal.ofReal (1 / 4) := by
  rw [measure_sub_mul_measure_setOf_lt_eq_tsum _ _ ENNReal.ofReal_ne_top, tsum_randomizedResponse]
  rfl

/-- The bound `δ = 1/4` at `ε = log 2` is sharp. -/
example {δ : ℝ≥0∞} (hδ : δ < ENNReal.ofReal (1 / 4)) :
    ¬ DifferentiallyPrivate (fun _ _ ↦ True) randomizedResponse (Real.log 2) δ := by
  rw [(hockeyStick_characterization.2 _ randomizedResponse _).1, Real.exp_log two_pos]
  intro h
  have := h (x := true) (y := false) trivial
  rw [tsum_randomizedResponse] at this
  simp only [Bool.true_eq_false, ↓reduceIte] at this
  exact absurd this (not_le.mpr hδ)

/-- Randomized response with probabilities `3/4` and `1/4` is `(log 3, 0)`-differentially private:
no output is more than three times as likely under one input as under the other. -/
example : DifferentiallyPrivate (fun _ _ ↦ True) randomizedResponse (Real.log 3) 0 := by
  rw [(hockeyStick_characterization.2 _ randomizedResponse _).2, Real.exp_log three_pos]
  intro x y _ r
  rw [randomizedResponse_singleton, randomizedResponse_singleton]
  split_ifs <;> rw [← ENNReal.ofReal_mul (by norm_num)] <;>
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- It is not `(log 2, 0)`-differentially private: the output `true` is three times as likely
under the input `true` as under `false`. -/
example : ¬ DifferentiallyPrivate (fun _ _ ↦ True) randomizedResponse (Real.log 2) 0 := by
  rw [(hockeyStick_characterization.2 _ randomizedResponse _).2, Real.exp_log two_pos]
  intro h
  have := h (x := true) (y := false) trivial true
  simp only [randomizedResponse_singleton, Bool.true_eq_false, ↓reduceIte] at this
  rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this

/-- Between different inputs, the mechanism that releases its input has divergence `1` at every
factor. -/
theorem tsum_dirac {c : ℝ≥0∞} {x y : Bool} (hxy : x ≠ y) :
    ∑' r, (Measure.dirac x {r} - c * Measure.dirac y {r}) = 1 := by
  rw [tsum_fintype, Fintype.sum_bool]
  cases x <;> cases y <;> simp at hxy ⊢

/-- The mechanism that releases its input is `(ε, δ)`-differentially private for the relation `≠`
exactly when `1 ≤ δ`, whatever `ε`. -/
example {ε : ℝ} {δ : ℝ≥0∞} :
    DifferentiallyPrivate (fun x y : Bool ↦ x ≠ y) (fun b ↦ Measure.dirac b) ε δ ↔ 1 ≤ δ := by
  rw [differentiallyPrivate_iff_tsum_sub_le]
  exact ⟨fun h ↦ (tsum_dirac (by decide : true ≠ false)).symm.trans_le (h (by decide)),
    fun h _ _ hxy ↦ (tsum_dirac hxy).trans_le h⟩

end Cslib.Crypto.PrivacyTests.HockeyStick
