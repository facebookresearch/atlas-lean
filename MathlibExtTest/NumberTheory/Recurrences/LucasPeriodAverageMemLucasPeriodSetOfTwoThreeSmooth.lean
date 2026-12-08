/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMemLucasPeriodSetOfTwoThreeSmooth
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Tests for smooth moduli in Lucas period sets

Concrete nondegenerate pairs exercise both signs in case (i), and cases (ii), (iii), and (iv),
at moduli larger than the base moduli.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.12.
-/

namespace MathlibExtTest.NumberTheory.Recurrences
namespace LucasPeriodAverageMemLucasPeriodSetOfTwoThreeSmooth

open MetaMathlibExt

private theorem nondegenerate (p : ℕ) (hp : 3 ≤ p) (q : ℤ) (hq : q = 1 ∨ q = -1) :
    IsNondegenerateLucasPair p q := by
  have hq0 : q ≠ 0 := by rcases hq with rfl | rfl <;> norm_num
  refine ⟨hq0, ?_⟩
  intro a b hab habmul hf
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, mul_zero] at habmul
    exact hq0 (Int.cast_eq_zero.mp habmul.symm)
  have hnorm := hf.norm_eq_one
  rw [norm_div] at hnorm
  have heq : ‖a‖ = ‖b‖ := (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hb0)).mp hnorm
  have hmul : ‖a‖ * ‖b‖ = 1 := by
    rw [← norm_mul, habmul]
    rcases hq with rfl | rfl <;> norm_num
  have hb : ‖b‖ = 1 := by nlinarith [norm_nonneg b]
  have hle : ‖((p : ℤ) : ℂ)‖ ≤ 2 := by
    rw [← hab]
    calc
      ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ = 2 := by rw [heq, hb]; norm_num
  have hle' : (p : ℝ) ≤ 2 := by
    simpa only [Int.cast_natCast, Complex.norm_natCast] using hle
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

private theorem case_i_positive : 144 ∈ lucasPeriodSet ⟨7, -1, by decide⟩ ∧
    lucasAllAveragesIntegral ⟨7, -1, by decide⟩ 144 := by
  apply (mem_lucasPeriodSet_of_two_three_smooth ⟨7, -1, by decide⟩
    (nondegenerate 7 (by decide) (-1) (Or.inr rfl)) (by norm_num)).1
      (Or.inl (by decide)) (by decide) 144
  exact Or.inr ⟨1, 1, by norm_num⟩

private theorem case_i_negative : 144 ∈ lucasPeriodSet ⟨5, -1, by decide⟩ ∧
    lucasAllAveragesIntegral ⟨5, -1, by decide⟩ 144 := by
  apply (mem_lucasPeriodSet_of_two_three_smooth ⟨5, -1, by decide⟩
    (nondegenerate 5 (by decide) (-1) (Or.inr rfl)) (by norm_num)).1
      (Or.inr (by decide)) (by decide) 144
  exact Or.inr ⟨1, 1, by norm_num⟩

private theorem case_ii : 36 ∈ lucasPeriodSet ⟨7, 1, by decide⟩ ∧
    lucasAllAveragesIntegral ⟨7, 1, by decide⟩ 36 := by
  apply (mem_lucasPeriodSet_of_two_three_smooth ⟨7, 1, by decide⟩
    (nondegenerate 7 (by decide) 1 (Or.inl rfl)) (by norm_num)).2.1
      (by decide) (by decide) 36
  exact Or.inr ⟨1, 1, by norm_num⟩

private theorem case_iii : 72 ∈ lucasPeriodSet ⟨3, 1, by decide⟩ ∧
    lucasAllAveragesIntegral ⟨3, 1, by decide⟩ 72 := by
  apply (mem_lucasPeriodSet_of_two_three_smooth ⟨3, 1, by decide⟩
    (nondegenerate 3 (by decide) 1 (Or.inl rfl)) (by norm_num)).2.2.1
      (by decide) (by decide) 72
  exact Or.inr ⟨1, 1, by norm_num⟩

private theorem case_iv : 36 ∈ lucasPeriodSet ⟨3, -1, by decide⟩ ∧
    lucasAllAveragesIntegral ⟨3, -1, by decide⟩ 36 := by
  apply (mem_lucasPeriodSet_of_two_three_smooth ⟨3, -1, by decide⟩
    (nondegenerate 3 (by decide) (-1) (Or.inr rfl)) (by norm_num)).2.2.2 1
      (by decide) (by decide) (by norm_num) (by norm_num) (by decide) 36
  exact Or.inr ⟨1, 1, by norm_num⟩

end LucasPeriodAverageMemLucasPeriodSetOfTwoThreeSmooth
end MathlibExtTest.NumberTheory.Recurrences
