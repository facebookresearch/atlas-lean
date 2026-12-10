/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseHappyNegTwoIff
import Mathlib.Tactic.IntervalCases


/-!
# Happy numbers in base `-3`

This module proves `isNegBaseHappy_neg_three_iff`: the base-`-3` happy integers are exactly
those congruent to `1` modulo `2`, and they contain an arithmetic progression of step `2`.
The digit-square map preserves parity and decreases absolute value outside a finite range.

Statements from Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The
Fibonacci Quarterly 62 (2024), no. 2, 125–129.
-/

namespace MetaMathlibExt

private theorem digit_decomp (a : ℤ) :
    ∃ q d : ℤ, 0 ≤ d ∧ d < 3 ∧ a = -3 * q + d ∧
      negBaseSqDigitSum (-3) a = d ^ 2 + negBaseSqDigitSum (-3) q ∧
      (2 ≤ a.natAbs → q.natAbs < a.natAbs) := by
  let q := a / (-3)
  let d := a % (-3)
  have hd0 : 0 ≤ d := Int.emod_nonneg _ (by decide)
  have hd : d < 3 := by
    dsimp [d]
    rw [Int.emod_neg]
    exact Int.emod_lt_of_pos _ (by decide)
  have ha : a = -3 * q + d := (Int.mul_ediv_add_emod a (-3)).symm
  refine ⟨q, d, hd0, hd, ha, ?_, ?_⟩
  · rw [ha]
    exact digitSum_cons (by decide) hd0 hd
  · intro h
    omega

private theorem digit_properties (n : ℕ) (a : ℤ) (ha : a.natAbs ≤ n) :
    0 ≤ negBaseSqDigitSum (-3) a ∧ negBaseSqDigitSum (-3) a ≡ a [ZMOD 2] := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases hsmall : a.natAbs ≤ 1
    · have hlo : -1 ≤ a := by omega
      have hhi : a ≤ 1 := by omega
      interval_cases a <;> decide
    · obtain ⟨q, d, hd0, hd, ha_eq, hS, hlt⟩ := digit_decomp a
      have hq : q.natAbs < a.natAbs := hlt (by omega)
      obtain ⟨hSq, hmod⟩ := ih q.natAbs (by omega) q (by omega)
      have hd2 : d ^ 2 ≡ d [ZMOD 2] := by
        interval_cases d <;> decide
      have hb : (-3 : ℤ) ≡ 1 [ZMOD 2] := by decide
      constructor
      · rw [hS]
        exact add_nonneg (Int.sq_nonneg d) hSq
      · rw [hS, ha_eq]
        simpa [add_comm] using hd2.add (hmod.trans (by simpa using (hb.mul_right q).symm))

private theorem digit_iterate_modEq (k : ℕ) (a : ℤ) :
    (negBaseSqDigitSum (-3))^[k] a ≡ a [ZMOD 2] := by
  induction k with
  | zero => rw [Function.iterate_zero_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ((digit_properties _ _ (by rfl)).2).trans ih

private theorem digit_small_bound (a : ℤ) (ha : a.natAbs ≤ 17) :
    negBaseSqDigitSum (-3) a ≤ 13 := by
  have hlo : -17 ≤ a := by omega
  have hhi : a ≤ 17 := by omega
  interval_cases a <;> decide

private theorem digit_descent (n : ℕ) (a : ℤ) (ha : a.natAbs ≤ n)
    (hlarge : 18 ≤ a.natAbs) : (negBaseSqDigitSum (-3) a).natAbs < a.natAbs := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    obtain ⟨q, d, hd0, hd, ha_eq, hS, hlt⟩ := digit_decomp a
    have hq : q.natAbs < a.natAbs := hlt (by omega)
    have hd2 : d ^ 2 ≤ 4 := by
      interval_cases d <;> decide
    have hSnn := (digit_properties a.natAbs a (by rfl)).1
    have hcast : ((negBaseSqDigitSum (-3) a).natAbs : ℤ) =
        negBaseSqDigitSum (-3) a := by
      rw [Int.natCast_natAbs, abs_of_nonneg hSnn]
    by_cases hqlarge : 18 ≤ q.natAbs
    · have hSq := ih q.natAbs (by omega) q (by rfl) hqlarge
      have hSqnn := (digit_properties q.natAbs q (by rfl)).1
      have hqcast : ((negBaseSqDigitSum (-3) q).natAbs : ℤ) =
          negBaseSqDigitSum (-3) q := by
        rw [Int.natCast_natAbs, abs_of_nonneg hSqnn]
      omega
    · have hSq := digit_small_bound q (by omega)
      omega

private theorem happy_small (a : ℤ) (ha : a.natAbs ≤ 17) (hodd : a ≡ 1 [ZMOD 2]) :
    IsNegBaseHappy (-3) a := by
  have hlo : -17 ≤ a := by omega
  have hhi : a ≤ 17 := by omega
  interval_cases a <;> first
    | (exfalso; exact absurd hodd (by decide))
    | (exact ⟨5, by decide, by decide⟩)

private theorem happy_of_odd (n : ℕ) (a : ℤ) (ha : a.natAbs ≤ n)
    (hodd : a ≡ 1 [ZMOD 2]) : IsNegBaseHappy (-3) a := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases hsmall : a.natAbs ≤ 17
    · exact happy_small a hsmall hodd
    · have hlt := digit_descent a.natAbs a (by rfl) (by omega)
      have hmod := ((digit_properties a.natAbs a (by rfl)).2).trans hodd
      obtain ⟨k, hk, hreach⟩ := ih (negBaseSqDigitSum (-3) a).natAbs (by omega)
        (negBaseSqDigitSum (-3) a) (by rfl) hmod
      refine ⟨k + 1, by omega, ?_⟩
      simpa only [Function.iterate_succ_apply] using hreach

private theorem happy_iff_odd (a : ℤ) : IsNegBaseHappy (-3) a ↔ a ≡ 1 [ZMOD 2] := by
  constructor
  · rintro ⟨k, _, hk⟩
    have hmod := digit_iterate_modEq k a
    rw [hk] at hmod
    exact hmod.symm
  · exact happy_of_odd a.natAbs a (by rfl)

@[expose] public section

/-- **Happy numbers in base $-3$.** There is an integer $n$ such that $n + 2i$ is $(-3)$-happy for
every natural number $i$, and an integer $a$ is $(-3)$-happy if and only if $a \equiv 1 \pmod 2$.

This is part (2) of the Grundman–Harris theorem.

Source: Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), Article 62-2/grundman11162023, Theorem 1.1. -/
public theorem isNegBaseHappy_neg_three_iff :
    (∃ n : ℤ, ∀ i : ℕ, IsNegBaseHappy (-3) (n + 2 * i)) ∧
      ∀ a : ℤ, IsNegBaseHappy (-3) a ↔ a ≡ 1 [ZMOD 2] := by
  constructor
  · refine ⟨1, fun i => (happy_iff_odd _).mpr ?_⟩
    simp
  · exact happy_iff_odd

end

end MetaMathlibExt
