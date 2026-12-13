/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.SampleDistanceProfiles
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Extrema of two numbers and examples of sample profile discrepancies -/

open Set Finset Real MathlibExt.Probability.Statistics.Measurement

namespace SampleDistanceProfilesTest

-- Jiří Lebl, Basic Analysis I, v6.3, §1.3, Exercise 1.3.2(a,b), p. 39, https://www.jirka.org/ra/.
example (x y : ℝ) : max x y = (x + y + |x - y|) / 2 ∧
    min x y = (x + y - |x - y|) / 2 := by
  have h := two_nsmul_sup_eq_add_add_abs_sub x y
  have h' := two_nsmul_inf_eq_add_sub_abs_sub x y
  simp only [two_nsmul, abs_sub_comm y x] at h h'
  change max x y + max x y = _ at h
  change min x y + min x y = _ at h'
  constructor <;> linarith

private abbrev P {n : ℕ} (x : Fin n → ℝ) (t : ℝ) := ∑ i, |x i - t|
private def x : Fin 3 → ℝ := ![0, 4, 4]
private def y : Fin 3 → ℝ := ![2, 2, 4]

private lemma ord {n : ℕ} {a : Fin n → ℝ} (ha : Monotone a) : orderStatistic a = a := by
  funext i; simp [orderStatistic, Tuple.sort_eq_refl_iff_monotone.mpr ha]

private lemma ox : orderStatistic x = x := ord (Fin.monotone_iff_le_succ.mpr (by
  intro i; fin_cases i <;> norm_num [x]))
private lemma oy : orderStatistic y = y := ord (Fin.monotone_iff_le_succ.mpr (by
  intro i; fin_cases i <;> norm_num [y]))

-- Equal totals make the two exterior tails agree, but the profiles differ by four at 2.
example (r : ℝ) : (∀ t, |P x t - P y t| ≤ r) ↔ 4 ≤ r := by
  rw [sample_distance_profile_bound_iff]; simp only [ox, oy]
  constructor
  · intro h; simpa [Fin.sum_univ_succ, x, y] using h 1 (by decide)
  · intro h k hk; interval_cases k <;> norm_num [Fin.sum_univ_succ, x, y] <;> linarith

-- Checking only observations suffices to locate an actual global maximum.
example : ∃ t ∈ ({0, 2, 4} : Set ℝ), (∀ s, |P x s - P y s| ≤ |P x t - P y t|) ∧
    4 ≤ |P x t - P y t| := by
  obtain ⟨t, ht, H⟩ := exists_observation_max_sample_distance_profile x y
  have h : t ∈ ({0, 2, 4} : Set ℝ) := by
    rcases ht with (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> norm_num [x, y]
  have h₂ := H 2; norm_num [P, x, y, Fin.sum_univ_succ] at h₂
  exact ⟨t, h, H, by simpa [P, x, y, Fin.sum_univ_succ] using h₂⟩

-- Moving the middle entry from 0 to 1 is a sharp test of the recovery constant.
example : let a : Fin 3 → ℝ := ![0, 0, 3]
    let b : Fin 3 → ℝ := ![0, 1, 3]
    (∀ t, |P a t - P b t| ≤ 1) ∧ |orderStatistic a 1 - orderStatistic b 1| = 1 := by
  intro a b
  have H (t : ℝ) : |P a t - P b t| ≤ 1 := by
    have eq : P a t - P b t = |0 - t| - |1 - t| := by simp [P, a, b, Fin.sum_univ_succ]
    rw [eq]; exact (abs_abs_sub_abs_le _ _).trans (by rw [show 0-t-(1-t) = -1 by ring]; norm_num)
  refine ⟨H, le_antisymm (orderStatistic_error_le_of_sample_distance_profile H 1) ?_⟩
  have ha : Monotone a := Fin.monotone_iff_le_succ.mpr (by intro i; fin_cases i <;> norm_num [a])
  have hb : Monotone b := Fin.monotone_iff_le_succ.mpr (by intro i; fin_cases i <;> norm_num [b])
  rw [ord ha, ord hb]; norm_num [a,b]

-- These samples have the same distinct values, but their multiplicities differ.
example : let a : Fin 3 → ℝ := ![0, 0, 2]
    let b : Fin 3 → ℝ := ![0, 2, 2]
    ¬ ∃ e : Equiv.Perm (Fin 3), ∀ i, a i = b (e i) := by
  intro a b h
  have H := (exists_relabel_iff_sample_distance_on_observations a b).mp h 0
    (Or.inl ⟨0, by norm_num [a]⟩)
  norm_num [a, b, Fin.sum_univ_succ] at H

-- The single cut for empty samples gives the threshold zero, not a vacuous bound.
example (a b : Fin 0 → ℝ) (r : ℝ) : (∀ t, |P a t - P b t| ≤ r) ↔ 0 ≤ r := by
  rw [sample_distance_profile_bound_iff]; simp

-- Agreement on the observed values recovers a genuine reordering, including the repeated zero.
example : let a : Fin 3 → ℝ := ![0, 0, 3]
    let b : Fin 3 → ℝ := ![3, 0, 0]
    ∃ e : Equiv.Perm (Fin 3), (∀ i, a i = b (e i)) ∧ e 0 ≠ 0 := by
  intro a b
  obtain ⟨e, he⟩ := (exists_relabel_iff_sample_distance_on_observations a b).mpr (by
    intro t ht
    rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i <;> norm_num [a, b, Fin.sum_univ_succ])
  refine ⟨e, he, fun h ↦ ?_⟩
  have hz := he 0
  rw [h] at hz
  norm_num [a, b] at hz

end SampleDistanceProfilesTest
