/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Probability.DiversityStatistics
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.RealSqrt

open MathlibExt.Probability.DiversityStatisticsWanted

-- Even with arbitrarily many zero entries, only zero is attained at total zero.
example : giniSimpsonCount 0 = 1 := by
  apply Set.ncard_eq_one.mpr
  refine ⟨0, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨l, hl, rfl⟩
    apply List.sum_eq_zero_iff.mpr
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    simp [List.sum_eq_zero_iff.mp hl b hb]
  · exact Set.singleton_subset_iff.mpr ⟨[], rfl, rfl⟩

-- At total two, [1, 1] and [2] realize both values allowed by the bound.
example : giniSimpsonCount 2 = 2 := by
  apply le_antisymm
  · have h := giniSimpsonCount_le 2
    norm_num at h
    exact_mod_cast h
  · let values := {s : ℕ | ∃ l : List ℕ, l.sum = 2 ∧ (l.map (fun a => a ^ 2)).sum = s}
    change 2 ≤ values.ncard
    have hfin : values.Finite := by
      apply (Set.finite_Iic 4).subset
      rintro _ ⟨l, hl, rfl⟩
      calc
        (l.map (fun a => a ^ 2)).sum ≤ (l.map (fun a => 2 * a)).sum := by
          apply List.sum_le_sum
          intro a ha
          simpa only [sq] using Nat.mul_le_mul_right a (hl ▸ List.le_sum_of_mem ha)
        _ = 4 := by simpa [hl] using l.sum_map_mul_left id 2
    have hsub : {2, 4} ⊆ values := by
      refine Set.insert_subset (show 2 ∈ values from ⟨[1, 1], rfl, rfl⟩) ?_
      exact Set.singleton_subset_iff.mpr ⟨[2], rfl, rfl⟩
    simpa [Set.ncard_pair (by decide : (2 : ℕ) ≠ 4)] using Set.ncard_le_ncard hsub hfin

-- A sample of size one has exactly one Shannon value, even with zero-count types.
example : shannonCount 1 = 1 := by
  apply Set.ncard_eq_one.mpr
  refine ⟨0, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨l, hl, rfl⟩
    have hsum : (l.map (fun a : ℕ => ((a : ℝ) / 1) * Real.log ((a : ℝ) / 1))).sum = 0 := by
      apply List.sum_eq_zero
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      have hle : a ≤ 1 := hl ▸ List.le_sum_of_mem ha
      have ha' : a = 0 ∨ a = 1 := by omega
      rcases ha' with rfl | rfl <;> simp
    change -((l.flatMap (fun a : ℕ => [(a : ℝ)])).map
      (fun a => a / ((1 : ℕ) : ℝ) * Real.log (a / ((1 : ℕ) : ℝ)))).sum ∈ ({0} : Set ℝ)
    simp only [← List.map_eq_flatMap, List.map_map, Function.comp_def, Nat.cast_one,
      hsum, neg_zero, Set.mem_singleton_iff]
  · exact Set.singleton_subset_iff.mpr ⟨[0, 1, 0], rfl, by simp⟩

example : (shannonCount 1 : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 / 3)) := by
  simpa only [Nat.cast_one, Real.sqrt_one, mul_one] using shannonCount_le 1 le_rfl

-- The uniform two-cell vector has no remainder and attains both ends.
example : diversitySmin (1 / 2) = Real.log 2 ∧ diversitySmax 2 (1 / 2) = Real.log 2 := by
  rw [diversitySmin_eq_of_mul_add (q := 2) (r := 0) le_rfl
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
  rw [diversitySmin_eq_of_mul_add (q := 2) (r := 1 / 5) (by norm_num)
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

-- Two vectors with J = 11/27 attain opposite ends of the same nondegenerate interval.
-- In the equal-tail vector, two copies of its largest entry would exceed total mass one.
example :
    let u : Fin 3 → ℝ := ![4 / 9, 1 / 9, 4 / 9]
    let v : Fin 3 → ℝ := ![2 / 9, 5 / 9, 2 / 9]
    (∑ i, u i ^ 2) = 11 / 27 ∧ (∑ i, v i ^ 2) = 11 / 27 ∧
      diversityMmin (∑ i, u i ^ 2) = u 2 ∧ diversityMmax 3 (∑ i, v i ^ 2) = v 1 := by
  dsimp only
  have hc : ⌈(11 / 27 : ℝ)⁻¹⌉ = 3 := Int.ceil_eq_iff.mpr (by norm_num)
  norm_num [Fin.sum_univ_succ, diversityMmin, diversityMmax, hc, Real.sqrt_div]

-- The reciprocal-integer breakpoint with a zero cell: the lower endpoint is still sharp.
example : diversityMmin (1 / 2) = 1 / 2 ∧ diversityMmax 3 (1 / 2) = 2 / 3 := by
  norm_num [diversityMmin, diversityMmax]

-- Apply the public theorem when the first cell is empty and two other cells tie for the maximum.
example : diversityMmin (1 / 2) ≤ 1 / 2 ∧ 1 / 2 ≤ diversityMmax 3 (1 / 2) := by
  let p : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
  have h := diversityMmin_le_max_le_diversityMmax (by decide : 2 ≤ 3) p
    (by intro i; fin_cases i <;> norm_num [p]) (by norm_num [p, Fin.sum_univ_succ])
    ⟨1, 2, by decide, by norm_num [p], by norm_num [p]⟩ (1 / 2) (by
      refine ⟨⟨1, by norm_num [p]⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> norm_num [p])
  convert h using 2 <;> norm_num [p, Fin.sum_univ_succ]
