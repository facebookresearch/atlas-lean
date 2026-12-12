/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralPellBisectorsBisectorEquationIntSolution
import MathlibExt.NumberTheory.NegativePellSequences

/-!
# Tests for integer solutions of the bisector equation

The classification gives the general family for slopes of the same sign and the exceptional
family for slopes of opposite signs. Concrete instances cover both families, swapping slopes,
and a common change of sign. The general instance has a nonunit quotient denominator.

## References

- Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
  Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 3.
-/

namespace MathlibExtTest.NumberTheory.GeneralPellBisectorsBisectorEquationIntSolution

open MetaMathlibExt

private def generalFamily (a b c : ℤ) : Prop :=
  ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    ∃ d m n : ℕ, 1 < d ∧ Squarefree d ∧ (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) ∧
      0 < m ∧ 0 < n ∧
      let t : ℤ × ℤ × ℤ := (s * negPellF d ((2 * m - 1) * (2 * n - 1)),
        s * negPellF d ((2 * m - 1) * (2 * n + 1)),
        s * (negPellG d ((2 * m - 1) * (2 * n)) / negPellG d (2 * m - 1)))
      (a, b, c) = t ∨ (b, a, c) = t

private def exceptionalFamily (a b c : ℤ) : Prop :=
  ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ n : ℕ, 0 < n ∧
    let t : ℤ × ℤ × ℤ := (s * negPellF 2 (2 * n - 1), -(s * negPellF 2 (2 * n + 1)),
      s * negPellF 2 (2 * n))
    (a, b, c) = t ∨ (b, a, c) = t

private theorem first_coordinate_pos (d r : ℕ) (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (hr : 0 < r) : 0 < negPellF d r := by
  have hGmono := (negPell_sequences_basic d hd hneg).2.1
  have hg : 0 < negPellG d r := by simpa using hGmono hr
  exact lt_of_lt_of_le hg (negPellG_le_negPellF d hd hneg r).1

private theorem classify_same_sign (a b c : ℤ) (hab : |a| ≠ |b|)
    (h : (a - c) ^ 2 * (b ^ 2 + 1) = (b - c) ^ 2 * (a ^ 2 + 1))
    (hsign : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) : generalFamily a b c := by
  obtain ⟨s, hs, hgen | hexc⟩ := bisector_equation_int_solution a b c hab h
  · exact ⟨s, hs, hgen⟩
  · obtain ⟨n, hn, ht⟩ := hexc
    have hneg : ∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = -1 := ⟨1, 1, by norm_num⟩
    have hf := first_coordinate_pos 2 (2 * n - 1) (by decide) hneg (by omega)
    have hg := first_coordinate_pos 2 (2 * n + 1) (by decide) hneg (by omega)
    rcases hs with rfl | rfl <;> rcases ht with ht | ht <;>
      rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      have hA := congrArg Prod.fst ht <;>
      have hB := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) ht <;>
      simp only [one_mul, neg_one_mul, neg_neg] at hA hB <;> omega

private theorem classify_opposite_sign (a b c : ℤ) (hab : |a| ≠ |b|)
    (h : (a - c) ^ 2 * (b ^ 2 + 1) = (b - c) ^ 2 * (a ^ 2 + 1))
    (hsign : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) : exceptionalFamily a b c := by
  obtain ⟨s, hs, hgen | hexc⟩ := bisector_equation_int_solution a b c hab h
  · obtain ⟨d, m, n, hd, -, hneg, hm, hn, ht⟩ := hgen
    have hi : 0 < (2 * m - 1) * (2 * n - 1) := Nat.mul_pos (by omega) (by omega)
    have hj : 0 < (2 * m - 1) * (2 * n + 1) := Nat.mul_pos (by omega) (by omega)
    have hf := first_coordinate_pos d _ hd hneg hi
    have hg := first_coordinate_pos d _ hd hneg hj
    rcases hs with rfl | rfl <;> rcases ht with ht | ht <;>
      rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      have hA := congrArg Prod.fst ht <;>
      have hB := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) ht <;>
      simp only [one_mul, neg_one_mul] at hA hB <;> omega
  · exact ⟨s, hs, hexc⟩

private theorem general_instance : generalFamily 7 1393 14 :=
  classify_same_sign 7 1393 14 (by norm_num) (by norm_num) (by norm_num)

private theorem general_swapped_negated_instance : generalFamily (-1393) (-7) (-14) :=
  classify_same_sign (-1393) (-7) (-14) (by norm_num) (by norm_num) (by norm_num)

private theorem exceptional_instance : exceptionalFamily 1 (-7) 3 :=
  classify_opposite_sign 1 (-7) 3 (by norm_num) (by norm_num) (by norm_num)

private theorem exceptional_swapped_negated_instance : exceptionalFamily 7 (-1) (-3) :=
  classify_opposite_sign 7 (-1) (-3) (by norm_num) (by norm_num) (by norm_num)

end MathlibExtTest.NumberTheory.GeneralPellBisectorsBisectorEquationIntSolution
