/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.GelinCesaroAlternatingSum
import Mathlib.Data.Int.Fib.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the alternating Gelin–Cesàro sum -/

namespace MetaMathlibExt.generalized_fibonacci_gelin_cesaro_alternating_sum.Tests

/-- The sequence with parameter zero and alternating values one and two. -/
private noncomputable def periodTwo (i : ℤ) : ℝ := if Even i then 1 else 2

-- Both boundary ratios are defined for every length, including the empty sum.
-- Here γ = 3, and the unsigned summand is 10 at both parities.
example (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j - 1) * 10 = 5 + 5 * (-1 : ℝ) ^ (n + 1) := by
  have hrec (i : ℤ) : periodTwo (i + 2) = 0 * periodTwo (i + 1) + periodTwo i := by
    simp [periodTwo]
  have hnz (i : ℤ) : periodTwo i ≠ 0 := by
    unfold periodTwo
    split <;> norm_num
  have h := generalized_fibonacci_gelin_cesaro_alternating_sum periodTwo 0 hrec n (-3)
    (fun j _ => by simp [hnz]) (hnz _) (hnz _) (hnz _) (hnz _)
  convert! h using 1
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (j : ℤ) % 2 = 0 <;>
      simp (disch := omega) only [periodTwo, neg_one_zpow_eq_ite, Int.even_iff,
        ite_eq_left, ite_eq_right] <;> ring
  · by_cases hn : (n : ℤ) % 2 = 0 <;>
      simp (disch := omega) only [periodTwo, Int.even_iff, ite_eq_left, ite_eq_right] <;> ring

/-- The signed Fibonacci sequence with real values. -/
private noncomputable def F (i : ℤ) : ℝ := Int.fib i

-- At shift -6 the two summands use distinct nonzero negative-index Fibonacci numbers.
example :
    ∑ j ∈ Finset.Icc 1 (2 : ℕ), (-1 : ℝ) ^ (j - 1) * 4 * F ((j : ℤ) - 6) ^ 3 *
          (F ((j : ℤ) - 6 + 1) + F ((j : ℤ) - 6 - 1)) /
          (F ((j : ℤ) - 6 - 2) * F ((j : ℤ) - 6 - 1) * F ((j : ℤ) - 6 + 1) *
            F ((j : ℤ) - 6 + 2)) = 124 / 195 := by
  have hrec (i : ℤ) : F (i + 2) = 1 * F (i + 1) + F i := by
    simp [F, Int.fib_add_two, add_comm]
  have h := generalized_fibonacci_gelin_cesaro_alternating_sum F 1 hrec 2 (-6) (by
      intro j hj
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
      simp [F]
      omega)
    (by norm_num [F]) (by norm_num [F])
    (by norm_num [F]) (by norm_num [F])
  convert! h using 1
  · apply Finset.sum_congr rfl
    intro j _
    simp only [sub_eq_add_neg, one_pow]
    ring
  · norm_num [F, Int.fib, Int.even_iff, Nat.fib]

-- The two sides of the undivided identity, without assuming they agree.
private noncomputable def derivativeLeft (W : ℤ → ℝ) (k : ℤ) : ℝ :=
  (W (k - 1) + W (k - 3)) * W (k - 1) * W (k + 1) * W (k + 2) +
    W (k - 2) * (W k + W (k - 2)) * W (k + 1) * W (k + 2) +
    W (k - 2) * W (k - 1) * (W k + W (k + 2)) * W (k + 2) +
    W (k - 2) * W (k - 1) * W (k + 1) * (W (k + 3) + W (k + 1))

private noncomputable def derivativeRight (W : ℤ → ℝ) (p : ℝ) (k : ℤ) : ℝ :=
  2 * W k * (W (k + 1) + W (k - 1)) *
    (2 * W k ^ 2 + (-1 : ℝ) ^ k * ((p * W 0 * W 1 + W 0 ^ 2 - W 1 ^ 2) * (p ^ 2 - 1)))

private noncomputable def mixedPowers (i : ℤ) : ℝ := (2 : ℝ) ^ i + 2 * (-1 / 2 : ℝ) ^ i

private theorem mixedPowers_rec (i : ℤ) :
    mixedPowers (i + 2) = (3 / 2) * mixedPowers (i + 1) + mixedPowers i := by
  simp only [mixedPowers, show i + 2 = i + 1 + 1 by omega,
    zpow_add_one₀ (show (2 : ℝ) ≠ 0 by norm_num),
    zpow_add_one₀ (show (-1 / 2 : ℝ) ≠ 0 by norm_num)]
  ring

-- At k = -1 the signed seed is nonzero, so changing its sign would break this check.
example : derivativeLeft mixedPowers (-1) = -22365 / 32 ∧
    derivativeRight mixedPowers (3 / 2) (-1) = -22365 / 32 := by
  constructor <;> simp only [derivativeLeft, derivativeRight, mixedPowers, div_zpow] <;> norm_num

-- Independently check the p = 0 case on the period-two sequence.
example : derivativeLeft periodTwo (-1) = 40 ∧ derivativeRight periodTwo 0 (-1) = 40 := by
  constructor <;> norm_num [derivativeLeft, derivativeRight, periodTwo, Int.even_iff]

example : derivativeLeft mixedPowers (-1) = derivativeRight mixedPowers (3 / 2) (-1) :=
  generalized_fibonacci_gelin_cesaro_derivative mixedPowers (3 / 2) mixedPowers_rec (-1)

end MetaMathlibExt.generalized_fibonacci_gelin_cesaro_alternating_sum.Tests

namespace MetaMathlibExt.GelinCesaroFinite.Tests

private noncomputable def fibSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (Nat.fib (k + 2) : ℝ) ^ 2 *
    (Nat.fib (2 * k + 4) : ℝ) / ((Nat.fib (k + 2) : ℝ) ^ 4 - 1)

private noncomputable def lucasSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (lucasNumber (k + 2) : ℝ) ^ 2 *
    (Nat.fib (2 * k + 4) : ℝ) / ((lucasNumber (k + 2) : ℝ) ^ 4 - 25)

private theorem finite_fib_zero : fibSum 0 = 0 := by
  refine (alternating_sum_fib_sq_fib_div_fib_pow_four_sub (n := 0)).1.trans ?_
  norm_num [Nat.fib, Function.iterate_succ_apply']

private theorem finite_lucas_zero : lucasSum 0 = 0 := by
  refine (alternating_sum_fib_sq_fib_div_fib_pow_four_sub (n := 0)).2.trans ?_
  norm_num [Nat.fib, Function.iterate_succ_apply', lucasNumber]

private theorem finite_fib_one : fibSum 1 = 32 / 15 := by
  refine (alternating_sum_fib_sq_fib_div_fib_pow_four_sub (n := 1)).1.trans ?_
  norm_num [Nat.fib, Function.iterate_succ_apply']

private theorem finite_lucas_one : lucasSum 1 = 128 / 231 := by
  refine (alternating_sum_fib_sq_fib_div_fib_pow_four_sub (n := 1)).2.trans ?_
  norm_num [Nat.fib, Function.iterate_succ_apply', lucasNumber]

-- Three terms exercise both signs and give a different odd-length check from the singleton.
private theorem finite_fib_three : fibSum 3 = 77 / 39 := by
  refine (alternating_sum_fib_sq_fib_div_fib_pow_four_sub (n := 3)).1.trans ?_
  norm_num [Nat.fib, Function.iterate_succ_apply']

private theorem finite_lucas_three : lucasSum 3 = 117 / 203 := by
  refine (alternating_sum_fib_sq_fib_div_fib_pow_four_sub (n := 3)).2.trans ?_
  norm_num [Nat.fib, Function.iterate_succ_apply', lucasNumber]

end MetaMathlibExt.GelinCesaroFinite.Tests
