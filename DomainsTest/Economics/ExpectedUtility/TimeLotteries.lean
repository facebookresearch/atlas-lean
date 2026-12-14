/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ExpectedUtility.TimeLotteries

/-! # Tests for `Domains.Economics.ExpectedUtility.TimeLotteries` -/

namespace DomainsTest.Economics.ExpectedUtility.TimeLotteries

open Convexity MathlibExt.Economics.ExpectedUtility
open MathlibExt.Economics.ExpectedUtility.TimeLotteries

/-- Prizes in `[1, 2]`, dates in `[0, ∞)`. -/
abbrev L := Lottery 1 2 (Set.Ici 0)

/-- The prize `1`. -/
def one : Set.Icc (1 : ℝ) 2 := ⟨1, by norm_num, by norm_num⟩

/-- The date `t ≥ 0`. -/
def date (t : ℝ) (ht : 0 ≤ t) : Set.Ici (0 : ℝ) := ⟨t, ht⟩

/-- The nonnegative reals form a date set (continuous time). -/
example : IsDateSet (Set.Ici (0 : ℝ)) :=
  ⟨Set.mem_Ici.2 le_rfl, subset_rfl, Or.inr Set.ordConnected_Ici⟩

/-- `{0, 1, 2}` is a discrete date set. -/
example : IsDiscreteDates ({0, 1, 2} : Set ℝ) := by
  refine ⟨2, ?_⟩
  ext t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, le_rfl, by norm_num⟩
  · rintro ⟨n, hn, rfl⟩
    have : n ≤ 2 := by exact_mod_cast hn
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    all_goals norm_num

/-- A fifty-fifty time lottery over dates `1` and `3` with prize `1` has mean date `2`. -/
example :
    meanDate
      (half (sure one (date 1 (by norm_num))) (sure one (date 3 (by norm_num))) : L) = 2 := by
  simp only [meanDate, half, mix_weights, sure, StdSimplex.weights_single]
  rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_smul_index' (by simp),
    Finsupp.sum_smul_index' (by simp), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]
  simp [date]
  norm_num

/-- That fifty-fifty lottery is a time lottery with prize `1`. -/
example :
    IsTimeLottery one
      (half (sure one (date 1 (by norm_num))) (sure one (date 3 (by norm_num))) : L) := by
  intro o ho
  classical
  simp only [half, mix_weights, sure, StdSimplex.weights_single] at ho
  rcases Finset.mem_union.1 (Finsupp.support_add ho) with h | h <;>
    · have := Finsupp.support_smul h
      simp only [Finsupp.mem_support_iff, Finsupp.single_apply, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at this
      rw [← this]

/-- A degenerate lottery is a time lottery with its prize, and its mean date is its date. -/
example (t : Set.Ici (0 : ℝ)) :
    IsTimeLottery one (sure one t : L) ∧ meanDate (sure one t : L) = t :=
  ⟨isTimeLottery_sure one t, meanDate_sure one t⟩

end DomainsTest.Economics.ExpectedUtility.TimeLotteries
