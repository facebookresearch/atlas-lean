/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetOfPEqNegQSubOne
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for period and average sets when `P = -Q - 1`

The pairs `(2, -3)` and `(4, -5)` exercise both even-`P` residue classes. The pair `(1, -2)`
exercises integral averages at an even divisor of `Q` and at the product of that divisor with
the nontrivial index-divisible member `3`.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetOfPEqNegQSubOne

open MetaMathlibExt

private theorem nondegenerate (r : ℕ) (hr : 2 ≤ r) :
    IsNondegenerateLucasPair ((r : ℤ) - 1) (-(r : ℤ)) := by
  refine ⟨by omega, ?_⟩
  intro α β hs hm hf
  push_cast at hs hm
  have hfactor : (α - (r : ℂ)) * (α + 1) = 0 := by
    linear_combination α * hs - hm
  have hn := hf.norm_eq_one
  rcases mul_eq_zero.mp hfactor with ha | ha
  · have he : α = (r : ℂ) := sub_eq_zero.mp ha
    subst α
    have hb : β = -1 := by linear_combination hs
    subst β
    have heq : (r : ℝ) = 1 := by simpa [norm_div] using hn
    norm_cast at heq
    omega
  · have he : α = -1 := eq_neg_of_add_eq_zero_left ha
    subst α
    have hb : β = (r : ℂ) := by linear_combination hs
    subst β
    have heq : (r : ℝ)⁻¹ = 1 := by simpa [norm_div] using hn
    rw [inv_eq_one] at heq
    norm_cast at heq
    omega

private def pTwo : LucasSequenceParams := ⟨2, -3, by decide⟩
private def pFour : LucasSequenceParams := ⟨4, -5, by decide⟩
private def pOne : LucasSequenceParams := ⟨1, -2, by decide⟩

private theorem two_nondegenerate : IsNondegenerateLucasPair pTwo.p pTwo.q := by
  simpa [pTwo] using nondegenerate 3 (by decide)

private theorem four_nondegenerate : IsNondegenerateLucasPair pFour.p pFour.q := by
  simpa [pFour] using nondegenerate 5 (by decide)

private theorem one_nondegenerate : IsNondegenerateLucasPair pOne.p pOne.q := by
  simpa [pOne] using nondegenerate 2 (by decide)

private theorem two_mem_period : 2 ∈ lucasPeriodSet pTwo := by
  refine ⟨by decide, ⟨2, 1, by norm_num [pTwo]⟩, ?_⟩
  exact (lucasUPeriod_dvd_iff pTwo 2 2).mpr ⟨by decide, by decide⟩

private theorem four_mem_period : 2 ∈ lucasPeriodSet pFour := by
  refine ⟨by decide, ⟨3, 1, by norm_num [pFour]⟩, ?_⟩
  exact (lucasUPeriod_dvd_iff pFour 2 2).mpr ⟨by decide, by decide⟩

example : lucasUPeriod pTwo 2 = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply Function.minimalPeriod_eq_prime
  · decide
  · decide

example : lucasUPeriod pFour 2 = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply Function.minimalPeriod_eq_prime
  · decide
  · decide

example : Even (lucasUPeriod pTwo 2) :=
  (lucasAverageSet_of_p_eq_neg_q_sub_one pTwo two_nondegenerate (by decide)).1
    2 (by decide) two_mem_period.2.1

example : Even (lucasUPeriod pFour 2) :=
  (lucasAverageSet_of_p_eq_neg_q_sub_one pFour four_nondegenerate (by decide)).1
    2 (by decide) four_mem_period.2.1

example : Even (lucasUPeriod pOne 3) :=
  (lucasAverageSet_of_p_eq_neg_q_sub_one pOne one_nondegenerate (by decide)).1
    3 (by decide) ⟨1, 1, by norm_num [pOne]⟩

example : ¬ (2 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 2, lucasU pTwo i :=
  (lucasAverageSet_of_p_eq_neg_q_sub_one pTwo two_nondegenerate (by decide)).2.2.1
    (by decide) 2 (by decide) two_mem_period

example : ¬ (2 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 2, lucasU pFour i :=
  (lucasAverageSet_of_p_eq_neg_q_sub_one pFour four_nondegenerate (by decide)).2.2.1
    (by decide) 2 (by decide) four_mem_period

example : lucasAverageSet pTwo = {1} :=
  (lucasAverageSet_of_p_eq_neg_q_sub_one pTwo two_nondegenerate (by decide)).2.2.2.1
    (by decide)

example : lucasAverageSet pFour = {1} :=
  (lucasAverageSet_of_p_eq_neg_q_sub_one pFour four_nondegenerate (by decide)).2.2.2.1
    (by decide)

example : lucasAllAveragesIntegral pOne 2 :=
  (lucasAverageSet_of_p_eq_neg_q_sub_one pOne one_nondegenerate (by decide)).2.1
    (by decide) 2 (by decide) (by decide)

example : lucasPeriodSet pOne = {1} :=
  (lucasAverageSet_of_p_eq_neg_q_sub_one pOne one_nondegenerate (by decide)).2.2.2.2.1
    (by decide)

private theorem three_mem_index : 3 ∈ lucasIndexDivisibleSet pOne := by
  exact ⟨by decide, ⟨1, 1, by norm_num [pOne]⟩, by decide⟩

example : Even pOne.q ∧ Odd 3 ∧ lucasAllAveragesIntegral pOne 6 := by
  obtain ⟨hq, hproduct⟩ :=
    (lucasAverageSet_of_p_eq_neg_q_sub_one pOne one_nondegenerate (by decide)).2.2.2.2.2
      (by decide)
  exact ⟨hq, hproduct 2 3 (by decide) (by decide) three_mem_index⟩

example : ∑ i ∈ Finset.Icc 1 6, lucasU pOne i = 42 := by decide

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetOfPEqNegQSubOne
