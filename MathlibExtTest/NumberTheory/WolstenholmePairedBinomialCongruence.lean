/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WolstenholmePairedBinomialCongruence
import Mathlib.Tactic.NormNum.Prime

/-! # Tests for the paired binomial congruences modulo `p^7` -/

open MetaMathlibExt

private lemma higherHarmonic_ten_values :
    higherHarmonic 10 1 = 7381 / 2520 ∧ higherHarmonic 10 2 = 1968329 / 1270080 ∧
      higherHarmonic 10 4 = 43635917056897 / 40327580160000 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [higherHarmonic_succ 9, higherHarmonic_succ 8, higherHarmonic_succ 7, higherHarmonic_succ 6,
      higherHarmonic_succ 5, higherHarmonic_succ 4, higherHarmonic_succ 3, higherHarmonic_succ 2,
      higherHarmonic_succ 1, higherHarmonic_succ 0, higherHarmonic_zero] <;>
    decide +kernel

private def pairedRemainder : ℚ :=
  let a : ℚ := ((-2 : ℤ) : ℚ) * (11 : ℕ)
  ((Ring.choose (-23 : ℤ) 10 : ℤ) : ℚ) * ((Ring.choose (-12 : ℤ) 10 : ℤ) : ℚ) -
    (1 - a ^ 2 * higherHarmonic 10 2 +
      a ^ 4 / 2 * (higherHarmonic 10 2 ^ 2 - higherHarmonic 10 4))

private def inverseRemainder : ℚ :=
  (Nat.choose 21 10 : ℚ)⁻¹ - (1 + (11 : ℚ) ^ 2 * higherHarmonic 10 2 +
    (11 : ℚ) ^ 4 / 2 * (higherHarmonic 10 2 ^ 2 + higherHarmonic 10 4))

private lemma pairedRemainder_value :
    pairedRemainder = (11 : ℚ) ^ 7 * 1668407306518229 / 1428840000 := by
  unfold pairedRemainder
  rw [Ring.choose_neg, Ring.choose_neg]
  change ((Int.negOnePow 10 • Ring.choose ((32 : ℕ) : ℤ) 10 : ℤ) : ℚ) *
    ((Int.negOnePow 10 • Ring.choose ((21 : ℕ) : ℤ) 10 : ℤ) : ℚ) - _ = _
  simp only [Ring.choose_natCast, Nat.choose_eq_descFactorial_div_factorial,
    higherHarmonic_ten_values.2.1, higherHarmonic_ten_values.2.2]
  decide +kernel

private lemma inverseRemainder_value :
    inverseRemainder = -(11 : ℚ) ^ 7 * 223251197407969 / 169335509091840000 := by
  unfold inverseRemainder
  rw [Nat.choose_eq_descFactorial_div_factorial, higherHarmonic_ten_values.2.1,
    higherHarmonic_ten_values.2.2]
  decide +kernel

-- At the least admissible prime, both errors are nonzero for α = -2.
example : 7 ≤ padicValRat 11 pairedRemainder ∧ 7 ≤ padicValRat 11 inverseRemainder := by
  have h := ringChoose_mul_prime_sub_one_mul_congr 11 (-2) (by norm_num) (by decide)
  change (pairedRemainder = 0 ∨ 7 ≤ padicValRat 11 pairedRemainder) ∧
    (inverseRemainder = 0 ∨ 7 ≤ padicValRat 11 inverseRemainder) at h
  exact ⟨h.1.resolve_left (by rw [pairedRemainder_value]; norm_num),
    h.2.resolve_left (by rw [inverseRemainder_value]; norm_num)⟩

-- Compute all three errors independently at the least admissible prime, with `t = 2`.
private def harmonicRemainders : ℚ × ℚ × ℚ :=
  let H1 := higherHarmonic 10 1
  let H2 := higherHarmonic 10 2
  let H11 : ℚ := ∑ j ∈ Finset.Icc 1 (10 : ℕ), ∑ i ∈ Finset.Ico 1 j, 1 / ((i : ℚ) * j)
  let T : ℚ := 2
  let B : ℚ := Nat.choose 22 11
  (B - (T + (-T ^ 5 + 2 * T ^ 4 - T ^ 2) * 11 * H1 + T ^ 3 * (T - 1) ^ 2 * 11 ^ 2 * H11),
   B - (T + (-T ^ 5 + 2 * T ^ 4 - T ^ 2) * 11 * H1 - T ^ 3 * (T - 1) ^ 2 / 2 * 11 ^ 2 * H2),
   B - (T + T ^ 2 * (T - 1) * 11 * H1))

private lemma harmonicRemainders_value : harmonicRemainders =
    ((11 : ℚ) ^ 7 * 227 / 6300, (11 : ℚ) ^ 6 * 126593 / 317520, (11 : ℚ) ^ 5 * 2759 / 630) := by
  simp only [harmonicRemainders, higherHarmonic_ten_values.1, higherHarmonic_ten_values.2.1,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

example : 7 ≤ padicValRat 11 harmonicRemainders.1 ∧
    6 ≤ padicValRat 11 harmonicRemainders.2.1 ∧ 5 ≤ padicValRat 11 harmonicRemainders.2.2 := by
  have h := choose_mul_prime_prime_harmonic_congr 11 2 (by norm_num) (by decide)
  change (harmonicRemainders.1 = 0 ∨ 7 ≤ padicValRat 11 harmonicRemainders.1) ∧
    (harmonicRemainders.2.1 = 0 ∨ 6 ≤ padicValRat 11 harmonicRemainders.2.1) ∧
    (harmonicRemainders.2.2 = 0 ∨ 5 ≤ padicValRat 11 harmonicRemainders.2.2) at h
  exact ⟨h.1.resolve_left (by rw [harmonicRemainders_value]; norm_num),
    h.2.1.resolve_left (by rw [harmonicRemainders_value]; norm_num),
    h.2.2.resolve_left (by rw [harmonicRemainders_value]; norm_num)⟩
