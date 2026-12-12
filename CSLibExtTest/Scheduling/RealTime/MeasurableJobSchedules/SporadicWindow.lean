/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.RealTime.MeasurableJobSchedules.SporadicWindow
import Mathlib.Tactic.NormNum

/-! Endpoint, translation, and non-saturating stream tests for sporadic demand. -/

open scoped NNReal

namespace Cslib.Scheduling.RealTime.SporadicTasks.Tests

private def τ : Task := ⟨2, 5, 3, by norm_num, by norm_num⟩
private def slow : Task := ⟨2, 10, 3, by norm_num, by norm_num⟩
private def tasks (_ : Fin 1) := τ
private def slower (_ : Fin 1) := slow

example : τ ∈ constrainedDeadlineSporadicTasks.val :=
  (constrainedDeadlineSporadicTasks.property τ).mpr (by norm_num [τ])

private theorem exactCount (L : ℝ≥0) (k : ℕ) (lo : (k : ℝ≥0) * τ.T + τ.D ≤ L)
    (hi : L < ((k + 1 : ℕ) : ℝ≥0) * τ.T + τ.D) : jobBound τ L = k + 1 := by
  have lower := (lt_jobBound_iff τ L k).mpr lo
  have upper : ¬ k + 1 < jobBound τ L := fun h => hi.not_ge ((lt_jobBound_iff ..).mp h)
  omega

private theorem twoDue : jobBound τ 8 = 2 := exactCount 8 1 (by norm_num [τ]) (by norm_num [τ])

-- Before the first deadline the capacity is zero. Equality at the first and second
-- deadlines counts the job; the fractional window immediately below 8 still fits one.
example : jobBound τ 2 = 0 ∧ jobBound τ 3 = 1 ∧ jobBound τ (15 / 2) = 1 ∧ jobBound τ 8 = 2 := by
  refine ⟨by norm_num [jobBound, τ], exactCount _ 0 (by norm_num [τ]) (by norm_num [τ]), ?_, twoDue⟩
  apply exactCount _ 0
  · rw [le_div_iff₀ (by norm_num)]; norm_num [τ]
  · rw [div_lt_iff₀ (by norm_num)]; norm_num [τ]

example (a : ℝ≥0) : dueJobs τ (packedJobs tasks a 0) a 8 = {0, 1} := by
  have eq := (packedJobs_attain tasks a 8).2 0
  change dueJobs τ (packedJobs tasks a 0) a 8 = Finset.range (jobBound τ 8) at eq
  rw [eq, twoDue]; decide

-- The initial job misses the translated window even though its deadline lies inside it.
-- The second job qualifies because it is released after the left endpoint and is due
-- exactly at the right endpoint.
example : 0 ∉ dueJobs τ (packedJobs tasks 0 0) 2 6 ∧ 1 ∈ dueJobs τ (packedJobs tasks 0 0) 2 6 := by
  have adm := (packedJobs_attain tasks 0 8).1.1
  change 0 ∉ dueJobs (tasks 0) _ _ _ ∧ 1 ∈ dueJobs (tasks 0) _ _ _
  rw [mem_dueJobs_iff (fun j => (adm 0 j).1) (fun j => (adm 0 j).2.2.ge),
    mem_dueJobs_iff (fun j => (adm 0 j).1) (fun j => (adm 0 j).2.2.ge)]; norm_num [packedJobs, tasks, τ]

-- A stream of period 10 is legal for the period-5 minimum but uses only half the
-- available demand in an interval of length 8.
private theorem slow_admissible : Admissible tasks (packedJobs slower 0) := by
  intro i k
  have step := (packedJobs_attain slower 0 8).1.2 i k
  rw [step]; refine ⟨add_le_add_right (by norm_num [slower, tasks, slow, τ]) _, le_rfl, rfl⟩

private theorem slow_window : dueJobs τ (packedJobs slower 0 0) 0 8 = {0} := by
  ext k
  rw [show τ = tasks 0 from rfl, mem_dueJobs_iff (fun j => (slow_admissible 0 j).1)
    (fun j => (slow_admissible 0 j).2.2.ge), Finset.mem_singleton]
  cases k with
  | zero => norm_num [packedJobs, slower, slow]
  | succ k =>
    simp [packedJobs, slower, slow, add_mul]
    exact lt_of_lt_of_le (by norm_num : (8 : ℝ≥0) < 10 + 3)
      (add_le_add_left le_add_self 3)

example : (dueJobs τ (packedJobs slower 0 0) 0 8).card = 1 ∧
    (dueJobs τ (packedJobs tasks 0 0) 0 8).card = 2 := by
  rw [slow_window, show τ = tasks 0 from rfl, (packedJobs_attain tasks 0 8).2 0]
  simp [tasks, twoDue]

-- The slower stream requests 2 units versus the capacity of 4. Both statements are
-- about requested work in [0, 8], not execution under any priority assignment.
example : (∑ i, ∑ k ∈ dueJobs (tasks i) (packedJobs slower 0 i) 0 8,
      (packedJobs slower 0 i k).work) = 2 ∧
    (∑ i, ∑ k ∈ dueJobs (tasks i) (packedJobs tasks 0 i) 0 8,
      (packedJobs tasks 0 i k).work) = 4 := by
  have budget : (∑ i, (jobBound (tasks i) 8 : ℝ≥0) * (tasks i).C) = 4 := by
    rw [Fin.sum_univ_one]; change (jobBound τ 8 : ℝ≥0) * 2 = 4; rw [twoDue]; norm_num
  constructor
  · rw [Fin.sum_univ_one]; change (∑ _k ∈ dueJobs τ (packedJobs slower 0 0) 0 8, (2 : ℝ≥0)) = 2
    rw [slow_window]; simp
  · exact (window_work_bound_attained slow_admissible 0 8).2.trans budget

-- The count needs timing alone: relative deadline 4 is later than the nominal 3,
-- and work 9 exceeds the task's bound 2. The third release is still too late.
private def lateHeavy (k : ℕ) : Job where
  release := (k : ℝ≥0) * 5
  deadline := (k : ℝ≥0) * 5 + 4
  work := 9
  release_le_deadline := le_self_add

example : τ.C < (lateHeavy 0).work ∧ (dueJobs τ lateHeavy 0 8).card ≤ 2 := by
  refine ⟨by norm_num [τ, lateHeavy], ?_⟩
  rw [← twoDue]
  apply card_dueJobs_le
  · intro k; simp [lateHeavy, τ, add_mul]
  · intro k; norm_num [lateHeavy, τ]

-- With zero work, positive deadlines and periods still define a nonzero job count.
-- A deadline greater than the minimum separation is outside the constrained-deadline set.
example : let long : Task := ⟨0, 2, 5, by norm_num, by norm_num⟩
    long ∉ constrainedDeadlineSporadicTasks.val ∧ 1 < jobBound long 7 := by
  intro long; rw [constrainedDeadlineSporadicTasks.property, lt_jobBound_iff]; norm_num [long]

end Cslib.Scheduling.RealTime.SporadicTasks.Tests
