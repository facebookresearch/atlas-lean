/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetTwoPowOfPTwoModFour
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for powers of two when `P ≡ 2` and `-Q ≡ 1` modulo `4`

Focused checks of `lucasAverageSet_two_pow_of_p_two_mod_four` on the nondegenerate instance
`P = 2`, `Q = -1`: period membership, Lucas sums at exact 2-adic valuations, both least
even elements, least multiples with integral averages, and the average-set corollary.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetTwoPowOfPTwoModFour

/-- Test parameters $P = 2$, $Q = -1$: a nondegenerate Lucas pair with $P \equiv 2$ and
$-Q \equiv 1 \pmod 4$. -/
private def testParams : MetaMathlibExt.LucasSequenceParams where
  p := 2
  q := -1
  q_ne_zero := by norm_num

private theorem testParams_hp : testParams.p ≡ 2 [ZMOD 4] := by decide

private theorem testParams_hq : -testParams.q ≡ 1 [ZMOD 4] := by decide

private theorem testParams_nondegenerate :
    MetaMathlibExt.IsNondegenerateLucasPair testParams.p testParams.q := by
  refine ⟨testParams.q_ne_zero, fun α β hsum hprod hfin => ?_⟩
  have hP2 : testParams.p = 2 := rfl
  have hQ2 : testParams.q = -1 := rfl
  rw [hP2] at hsum
  rw [hQ2] at hprod
  norm_num at hsum hprod
  obtain ⟨n, hn0, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hβ : β ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hprod
    have h0z : (0:ℤ) = -1 := by exact_mod_cast hprod
    omega
  have hpow1 : (‖α / β‖) ^ n = 1 := by
    have h := congrArg (fun z : ℂ => ‖z‖) hpow
    rwa [norm_pow, norm_one] at h
  have hnorm1 : ‖α / β‖ = 1 := by
    by_contra hne
    have hn0' : n ≠ 0 := ne_of_gt hn0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 := pow_lt_one₀ (norm_nonneg _) hlt hn0'
      linarith
    · have hgt1 := one_lt_pow₀ hgt hn0'
      linarith
  have hnormβ : ‖β‖ ≠ 0 := norm_eq_zero.not.mpr hβ
  have hab : ‖α‖ = ‖β‖ := by
    rw [norm_div] at hnorm1
    exact (div_eq_one_iff_eq hnormβ).mp hnorm1
  have hmul : ‖α‖ * ‖β‖ = 1 := by
    have h := congrArg (fun z : ℂ => ‖z‖) hprod
    rwa [norm_mul, norm_neg, norm_one] at h
  have hsqβ : ‖β‖ ^ 2 = 1 := by
    have hsq : ‖β‖ * ‖β‖ = 1 := by rw [hab] at hmul; exact hmul
    rwa [← pow_two] at hsq
  have hsqα : ‖α‖ ^ 2 = 1 := by rw [hab]; exact hsqβ
  have hpara := parallelogram_law_with_norm ℂ α β
  rw [hsum] at hpara
  rw [hsqα, hsqβ] at hpara
  have h2norm : ‖(2:ℂ)‖ ^ 2 = 4 := by
    have h2c : (2:ℂ) = ((2:ℕ):ℂ) := by norm_cast
    rw [h2c, Complex.norm_natCast]
    norm_num
  rw [h2norm] at hpara
  have h0 : ‖α - β‖ ^ 2 = 0 := by linarith
  have hdiff : α - β = 0 := by
    have h0' : ‖α - β‖ * ‖α - β‖ = 0 := by rw [← pow_two]; exact h0
    rcases mul_eq_zero.mp h0' with h | h
    · exact norm_eq_zero.mp h
    · exact norm_eq_zero.mp h
  have hab_eq : α = β := sub_eq_zero.mp hdiff
  rw [hab_eq] at hsum hprod
  have h8 : (8:ℂ) = 0 := by linear_combination 4 * hprod - (2 * β + 2) * hsum
  have h8z : (8:ℤ) = 0 := by exact_mod_cast h8
  omega

private abbrev test_main :=
  MetaMathlibExt.lucasAverageSet_two_pow_of_p_two_mod_four testParams
    testParams_nondegenerate testParams_hp testParams_hq

/-- Case $i = 1$: $2$ lies in the period set. -/
private theorem test_mem_period_two : (2:ℕ) ∈ MetaMathlibExt.lucasPeriodSet testParams := by
  simpa using test_main.1 1 le_rfl

/-- Case $i = 3$: $8$ lies in the period set. -/
private theorem test_mem_period_eight : (8:ℕ) ∈ MetaMathlibExt.lucasPeriodSet testParams := by
  have h := test_main.1 3 (by norm_num)
  norm_num at h
  exact h

/-- Case $v_2(n) = 2$: $4 \mid U_1 + \dots + U_{12}$. -/
private theorem test_sum_twelve :
    ((4:ℕ):ℤ) ∣ ∑ i ∈ Finset.Icc 1 12, MetaMathlibExt.lucasU testParams i := by
  have h4 : (2:ℕ)^2 = 4 := by norm_num
  have h := test_main.2.1 12 2 le_rfl (by decide) (by decide)
  rwa [h4] at h

/-- Case $v_2(n) = 3$: $8 \mid U_1 + \dots + U_8$. -/
private theorem test_sum_eight :
    ((8:ℕ):ℤ) ∣ ∑ i ∈ Finset.Icc 1 8, MetaMathlibExt.lucasU testParams i := by
  have h8 : (2:ℕ)^3 = 8 := by norm_num
  have h := test_main.2.1 8 3 (by norm_num) (by decide) (by decide)
  rwa [h8] at h

/-- Least even element of the average set is $4$. -/
private theorem test_least_avg :
    IsLeast {x | 2 ∣ x ∧ x ∈ MetaMathlibExt.lucasAverageSet testParams} 4 :=
  test_main.2.2.1

/-- Least even element of the period set is $2$. -/
private theorem test_least_per :
    IsLeast {x | 2 ∣ x ∧ x ∈ MetaMathlibExt.lucasPeriodSet testParams} 2 :=
  test_main.2.2.2.1

/-- Case $k = 3$: $8$ is least among multiples of $8$ and has integral averages. -/
private theorem test_eight :
    IsLeast {x | 2 ^ 3 ∣ x ∧ x ∈ MetaMathlibExt.lucasAverageSet testParams} (2 ^ 3) ∧
      IsLeast {x | 2 ^ 3 ∣ x ∧ x ∈ MetaMathlibExt.lucasPeriodSet testParams} (2 ^ 3) ∧
      MetaMathlibExt.lucasAllAveragesIntegral testParams (2 ^ 3) :=
  test_main.2.2.2.2 3 (by norm_num)

/-- Corollary: $8$ lies in the average set. -/
private theorem test_mem_avg_eight : (8:ℕ) ∈ MetaMathlibExt.lucasAverageSet testParams := by
  have h8 : (2:ℕ)^3 = 8 := by norm_num
  have h := (test_eight.1).1.2
  rw [h8] at h
  exact h

/-- Integral averages at $4$ for the shifted Lucas recurrence. -/
private theorem test_shifted_sum_four :
    ((4:ℕ):ℤ) ∣ ∑ i ∈ Finset.Icc 1 4, MetaMathlibExt.lucasU testParams (i + 1) := by
  have havg := (test_main.2.2.2.2 2 le_rfl).2.2
  have hw : ∀ k, MetaMathlibExt.lucasU testParams (k + 2 + 1) =
      testParams.p * MetaMathlibExt.lucasU testParams (k + 1 + 1) -
        testParams.q * MetaMathlibExt.lucasU testParams (k + 1) := by
    intro k
    have e := MetaMathlibExt.lucasU_add_two testParams (k + 1)
    have i : k + 2 + 1 = k + 1 + 2 := by omega
    rw [i]
    exact e
  have h := havg (fun n => MetaMathlibExt.lucasU testParams (n + 1)) hw
  have h4 : (2:ℕ)^2 = 4 := by norm_num
  rw [h4] at h
  exact h

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetTwoPowOfPTwoModFour
