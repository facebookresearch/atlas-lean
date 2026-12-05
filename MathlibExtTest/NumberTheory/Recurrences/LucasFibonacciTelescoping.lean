/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.NatFib
import MathlibExt.NumberTheory.Recurrences.LucasFibonacciTelescoping

/-! # Tests for Lucas–Fibonacci telescoping relations and sums -/

namespace MetaMathlibExt.lucas_div_fib_sq_add_one_telescoping.Tests

-- At k = 0 the first denominator is one and the even Lucas number at zero is two.
example (L : ℤ → ℝ) (hL : ∀ m : ℤ, L m = Int.fib (m - 1) + Int.fib (m + 1)) :
    L 1 / 2 = 2 - L 2 / 2 ∧ L 1 / (2 * L 2) = 2 / L 2 - 1 / 2 := by
  have h := lucas_div_fib_sq_add_one_telescoping L hL 0
  have hzero : L 0 = 2 := by norm_num [hL]
  norm_num [hzero, Int.fib] at h ⊢
  exact h

-- At k = -2 both even Fibonacci numbers are negative and the odd Lucas number has negative index.
example (L : ℤ → ℝ) (hL : ∀ m : ℤ, L m = Int.fib (m - 1) + Int.fib (m + 1)) :
    L (-3) / 5 = L (-4) / 10 - L (-2) / 2 ∧
      L (-3) / (L (-4) * L (-2)) * 4 = 2 / L (-2) - 10 / L (-4) := by
  have h := lucas_div_fib_sq_add_one_telescoping L hL (-2)
  norm_num [Int.fib] at h
  exact h

end MetaMathlibExt.lucas_div_fib_sq_add_one_telescoping.Tests

namespace MathlibExtTest.NumberTheory.Recurrences.LucasFibonacciTelescoping

open MetaMathlibExt Filter Topology

-- The two sums at n = 1 have values 4/5 and 16/21. Compute each side separately.
example :
    (∑ k ∈ Finset.Icc 1 1,
        (lucasNumber (2 * k + 1) : ℝ) / ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1)) = 4 / 5 ∧
      (3 / 2 : ℝ) - (lucasNumber 4 : ℝ) / ((Nat.fib 4 : ℝ) ^ 2 + 1) = 4 / 5 ∧
      (∑ k ∈ Finset.Icc 1 1, (lucasNumber (2 * k + 1) : ℝ) /
          ((lucasNumber (2 * k) : ℝ) * (lucasNumber (2 * k + 2) : ℝ)) *
        (((Nat.fib (2 * k) : ℝ) ^ 2 + 1) * ((Nat.fib (2 * k + 2) : ℝ) ^ 2 + 1) /
          ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1))) = 16 / 21 ∧
      ((Nat.fib 4 : ℝ) ^ 2 + 1) / (lucasNumber 4 : ℝ) - 2 / 3 = 16 / 21 := by
  have h₂ : lucasNumber 2 = 3 := by norm_num [lucasNumber_add_one_eq_fib_add_fib 1]
  have h₃ : lucasNumber 3 = 4 := by norm_num [lucasNumber_add_one_eq_fib_add_fib 2]
  have h₄ : lucasNumber 4 = 7 := by norm_num [lucasNumber_add_one_eq_fib_add_fib 3]
  norm_num [h₂, h₃, h₄]

-- Check the vanishing boundary term independently: Cassini identifies it as
-- the sum of the reciprocals of its neighboring odd Fibonacci numbers.
private lemma even_ratio_tendsto_zero : Tendsto (fun n : ℕ =>
    (lucasNumber (2 * (n + 1)) : ℝ) / ((Nat.fib (2 * (n + 1)) : ℝ) ^ 2 + 1)) atTop (𝓝 0) := by
  have hg (c : ℕ) : Tendsto (fun n : ℕ => Nat.fib (2 * n + c)) atTop atTop := by
    refine tendsto_atTop.2 fun b => (eventually_ge_atTop (b + 1)).mono ?_
    intro n hn
    have := Nat.le_fib_add_one (2 * n + c)
    omega
  have ht (c : ℕ) : Tendsto (fun n : ℕ => (1 : ℝ) / Nat.fib (2 * n + c)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (hg c)
  refine (show Tendsto (fun n : ℕ => 1 / (Nat.fib (2 * n + 1) : ℝ) +
      1 / (Nat.fib (2 * n + 3) : ℝ)) atTop (𝓝 0) by simpa only [add_zero] using (ht 1).add (ht 3)).congr ?_
  intro n
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq (↑(2 * (n + 1)) : ℤ)
  have he : Even (↑(2 * (n + 1)) : ℤ) := ⟨(n : ℤ) + 1, by push_cast; ring⟩
  rw [he.natAbs.neg_one_pow,
    show (↑(2 * (n + 1)) : ℤ) + 1 = (↑(2 * n + 3) : ℤ) by omega,
    show (↑(2 * (n + 1)) : ℤ) - 1 = (↑(2 * n + 1) : ℤ) by omega] at h
  have hc : (Nat.fib (2 * (n + 1)) : ℝ) ^ 2 + 1 =
      (Nat.fib (2 * n + 3) : ℝ) * Nat.fib (2 * n + 1) := by
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.fib_natCast,
      Int.cast_natCast, Int.cast_one] at h'
    linear_combination -h'
  have hL := lucasNumber_add_one_eq_fib_add_fib (2 * n + 1)
  rw [← show 2 * (n + 1) = 2 * n + 1 + 1 by omega] at hL
  rw [hc, hL, Nat.cast_add, show 2 * n + 1 + 2 = 2 * n + 3 by omega]
  have h₁ : (Nat.fib (2 * n + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < 2 * n + 1)).ne'
  have h₃ : (Nat.fib (2 * n + 3) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < 2 * n + 3)).ne'
  field_simp
  ring

-- Obtain the series value independently of the theorem under test. Proposition 3
-- telescopes the partial sums, and Cassini gives the limit of their last term.
example : HasSum (fun k : ℕ => (lucasNumber (2 * (k + 1) + 1) : ℝ) /
    ((Nat.fib (2 * (k + 1) + 1) : ℝ) ^ 2 + 1)) (3 / 2) := by
  let f (k : ℕ) : ℝ :=
    (lucasNumber (2 * (k + 1) + 1) : ℝ) / ((Nat.fib (2 * (k + 1) + 1) : ℝ) ^ 2 + 1)
  let r (k : ℕ) : ℝ :=
    (lucasNumber (2 * (k + 1)) : ℝ) / ((Nat.fib (2 * (k + 1)) : ℝ) ^ 2 + 1)
  let L (m : ℤ) : ℝ := (Int.fib (m - 1) : ℝ) + (Int.fib (m + 1) : ℝ)
  have hL (m : ℕ) (hm : 0 < m) : L (m : ℤ) = (lucasNumber m : ℝ) := by
    have hp : (m : ℤ) - 1 = (↑(m - 1) : ℤ) := by omega
    have hs : (m : ℤ) + 1 = (↑(m + 1) : ℤ) := by omega
    have hb := lucasNumber_add_one_eq_fib_add_fib (m - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m), show m - 1 + 2 = m + 1 by omega] at hb
    rw [hb, Nat.cast_add]
    simp only [L, hp, hs, Int.fib_natCast, Int.cast_natCast]
  have hstep (k : ℕ) : f k = r k - r (k + 1) := by
    have h := (lucas_div_fib_sq_add_one_telescoping L (fun _ => rfl) (↑(k + 1) : ℤ)).1
    rw [show 2 * (↑(k + 1) : ℤ) = (↑(2 * (k + 1)) : ℤ) by omega,
      show (↑(2 * (k + 1)) : ℤ) + 1 = (↑(2 * (k + 1) + 1) : ℤ) by omega,
      show (↑(2 * (k + 1)) : ℤ) + 2 = (↑(2 * (k + 1 + 1)) : ℤ) by omega] at h
    simpa only [f, r, Int.fib_natCast, Int.cast_natCast, hL _ (by omega : 0 < 2 * (k + 1)),
      hL _ (by omega : 0 < 2 * (k + 1) + 1), hL _ (by omega : 0 < 2 * (k + 1 + 1))] using h
  have hzero : r 0 = 3 / 2 := by
    norm_num [r, lucasNumber_add_one_eq_fib_add_fib 1]
  refine (hasSum_iff_tendsto_nat_of_nonneg (f := f) (fun k => by unfold f; positivity) _).2 ?_
  simp_rw [hstep, Finset.sum_range_sub' r, hzero]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (3 / 2 : ℝ))).sub
    even_ratio_tendsto_zero

-- Client: obtain the infinite sum from the third conjunct of the public theorem.
example : HasSum (fun k : ℕ => (lucasNumber (2 * (k + 1) + 1) : ℝ) /
    ((Nat.fib (2 * (k + 1) + 1) : ℝ) ^ 2 + 1)) (3 / 2) :=
  (sum_lucas_div_fib_sq_add_one 1).2.2

end MathlibExtTest.NumberTheory.Recurrences.LucasFibonacciTelescoping
