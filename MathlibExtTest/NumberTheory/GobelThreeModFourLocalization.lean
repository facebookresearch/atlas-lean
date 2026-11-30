/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GobelThreeModFourLocalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-! # Tests for Göbel localization at primes congruent to three modulo four -/

open MetaMathlibExt

-- Compute the zero and nonzero cases at the smallest prime in the theorem.
example : padicValRat 3 (gobelSequence 1 0 3) = 0 ∧
    padicValRat 3 (gobelSequence 1 2 3) = 0 := by
  have hterm (l : ℕ) : gobelSequence 1 l 3 = l := by
    have h₂ := gobelSequence_succ 1 l 1 (by decide)
    have h₃ := gobelSequence_succ 1 l 2 (by decide)
    rw [gobelSequence_one] at h₂
    norm_num at h₂ h₃
    linarith only [h₂, h₃]
  rw [hterm, hterm]
  refine ⟨padicValRat.zero, ?_⟩
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2),
    Nat.cast_zero]

-- Compute the cubic recurrence over ℚ; neither the reduced numerator nor denominator is
-- divisible by 7, so the term is a 7-adic unit.
example : padicValRat 7 (gobelSequence 3 2 7) = 0 := by
  suffices h : ¬ ((7 : ℕ) : ℤ) ∣ (gobelSequence 3 2 7).num ∧ ¬ 7 ∣ (gobelSequence 3 2 7).den by
    simp only [padicValRat.multiplicity_sub_multiplicity, multiplicity_eq_zero_of_not_dvd h.1,
      multiplicity_eq_zero_of_not_dvd h.2, Nat.cast_zero, sub_self]
  have step (n : ℕ) (hn : 1 ≤ n) :
      gobelSequence 3 2 (n + 1) =
        gobelSequence 3 2 n * ((n : ℚ) + gobelSequence 3 2 n ^ 2) / (n + 1) := by
    apply (eq_div_iff (by positivity : (n + 1 : ℚ) ≠ 0)).mpr
    rw [mul_comm, gobelSequence_succ 3 2 n hn]
  rw [step 6 (by decide), step 5 (by decide), step 4 (by decide), step 3 (by decide),
    step 2 (by decide), step 1 (by decide), gobelSequence_one]
  decide +kernel

-- A client at an odd starting value, with the exponent inferred from the prime.
example : 0 ≤ padicValRat 7 (gobelSequence 3 3 7) :=
  gobelSequence_half_pred_mem_localization_of_three_mod_four 7 (by norm_num) (by decide)
    3 (by decide)
