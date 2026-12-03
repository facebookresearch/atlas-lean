/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Probability.DiversityStatistics

open MathlibExt.Probability.DiversityStatisticsWanted

-- Even with arbitrarily many zero entries, only zero is attained at total zero.
example : giniSimpsonCount 0 = 1 := by
  rw [giniSimpsonCount_eq_ncard_range_partition,
    Set.range_eq_singleton (y := 0) (fun _ => by simp), Set.ncard_singleton]

-- At total two, [1, 1] and [2] realize both values allowed by the bound.
example : giniSimpsonCount 2 = 2 := by
  apply le_antisymm
  · have h := giniSimpsonCount_le 2
    norm_num at h
    exact_mod_cast h
  · rw [giniSimpsonCount_eq_ncard_range_partition]
    have hsub : ({2, 4} : Set ℕ) ⊆ Set.range (fun p : Nat.Partition 2 =>
        (p.parts.map (fun a => a ^ 2)).sum) := by
      refine Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_)
      · exact ⟨Nat.Partition.ofSums 2 ([1, 1] : List ℕ) (by decide), by decide⟩
      · exact ⟨Nat.Partition.indiscrete 2, by decide⟩
    simpa [Set.ncard_pair (by decide : (2 : ℕ) ≠ 4)] using
      Set.ncard_le_ncard hsub (Set.finite_range _)

-- A sample of size one has exactly one Shannon value, even with zero-count types.
example : shannonCount 1 = 1 := by
  rw [shannonCount_eq_ncard_range_partition,
    Set.range_eq_singleton (y := 0) (fun _ => by simp), Set.ncard_singleton]

example : (shannonCount 1 : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 / 3)) := by
  simpa only [Nat.cast_one, Real.sqrt_one, mul_one] using shannonCount_le 1 le_rfl

-- The uniform two-cell vector has no remainder and attains both ends.
example : diversitySmin (1 / 2) = Real.log 2 ∧ diversitySmax 2 (1 / 2) = Real.log 2 := by
  rw [diversitySmin_eq_of_mul_add (q := 2) (r := 0) (by norm_num) le_rfl
    (by norm_num) (by norm_num), diversitySmax_eq_negMulLog_add (by decide)]
  have hlog : Real.log (1 / (2 : ℝ)) = -Real.log 2 := by rw [one_div, Real.log_inv]
  norm_num [Real.negMulLog_def]
  constructor <;> rw [hlog] <;> ring

-- Packing at 2/5 leaves a remainder of 1/5. A fourth, zero-mass cell contributes nothing.
example :
    let p : Fin 4 → ℝ := ![2 / 5, 2 / 5, 1 / 5, 0]
    diversitySmin (2 / 5) = ∑ i, Real.negMulLog (p i) ∧
      ∑ i, Real.negMulLog (p i) < diversitySmax 4 (2 / 5) := by
  dsimp only
  rw [diversitySmin_eq_of_mul_add (q := 2) (r := 1 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), diversitySmax_eq_negMulLog_add (by decide)]
  norm_num [Fin.sum_univ_succ]
  constructor
  · ring
  · have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have heq : Real.negMulLog (2 / 5) = 2 * Real.negMulLog (1 / 5) - (2 / 5) * Real.log 2 := by
      have h := Real.negMulLog_mul 2 (1 / 5)
      norm_num [Real.negMulLog_def] at h ⊢
      linarith
    linarith

-- Client: both inequalities apply to a probability vector on two cells.
example :
    diversitySmin (1 / 2) ≤ -∑ _i : Fin 2, (1 / 2 : ℝ) * Real.log (1 / 2) ∧
      -∑ _i : Fin 2, (1 / 2 : ℝ) * Real.log (1 / 2) ≤ diversitySmax 2 (1 / 2) := by
  refine diversitySmin_le_shannon_le_diversitySmax (by decide) (fun _ => 1 / 2)
    (fun _ => by norm_num) ?_ ⟨0, 1, by decide, by norm_num, by norm_num⟩ (1 / 2) ?_
  · norm_num [Fin.sum_univ_two]
  · rw [Set.range_const]
    exact ⟨by simp, fun _ hx => (Set.mem_singleton_iff.mp hx).le⟩
