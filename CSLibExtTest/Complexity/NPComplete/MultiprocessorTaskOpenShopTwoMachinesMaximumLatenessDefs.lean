/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeOpenShopTwoMachinesMaximumLateness
  (MultipurposeOpenShopTwoMachinesMaximumLatenessInstance Job Stage processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeOpenShopTwoMachinesMaximumLatenessInstance) :
    multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible i := by
  simp [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec, bitDecode_bitEncode]

/-- Two unit intervals with no common point start at different times. -/
private theorem unit_ne {x y : ℕ} (h : Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1))) :
    x ≠ y := fun e =>
  Finset.disjoint_left.mp h (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
/-- One job whose two operations use machines `0` and `1`, run one after the other. -/
private theorem two_stage_schedule :
    IsMPTOpenShopSchedule (n := 1) [[0], [1]] (fun _ _ => 1) (fun _ s => s) := by
  have hs : ∀ s : Fin [[0], [1]].length, s = 0 ∨ s = 1 := by decide
  have hj : ∀ x y : Fin 1, x = y := by decide
  refine ⟨by decide, fun i s i' s' hne ⟨k, h1, h2⟩ => ?_⟩
  rw [hj i i'] at hne
  rcases hs s with rfl | rfl <;> rcases hs s' with rfl | rfl
  · exact absurd rfl hne
  · simp at h1 h2; omega
  · simp at h1 h2; omega
  · exact absurd rfl hne
/-- Stages using machine `0` and machine `1`, one job of two unit operations, the due dates
`ds`, and the lateness bound `L = L⁺ - L⁻` as the pair `(L⁺, L⁻)`. -/
private abbrev oneJob (ds : List ℕ) (L : ℕ × ℕ) :
    MultipurposeOpenShopTwoMachinesMaximumLatenessInstance := ([[0], [1]], [[1, 1]], ds, L)

/-- Every processing time of `oneJob ds L` is `1`. -/
private theorem oneJob_p (ds : List ℕ) (L : ℕ × ℕ) :
    processingTime (oneJob ds L) = fun _ _ => 1 := by
  funext j s
  obtain ⟨j, hj⟩ := j
  obtain ⟨s, hs⟩ := s
  dsimp only [oneJob, processingTime] at *
  simp at hj hs
  subst hj
  interval_cases s <;> rfl

/-- With due date `2` the job completing at `2` is on time. -/
private theorem due_two_feasible :
    MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible (oneJob [2] (0, 0)) :=
  ⟨fun _ s => s, by rw [oneJob_p]; exact two_stage_schedule, by
    rw [oneJob_p]; unfold completionTime; decide⟩

/-- The two operations may not overlap, so the job completes at `2` or later, after its due
date `1`. -/
private theorem due_one_infeasible :
    ¬ MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible (oneJob [1] (0, 0)) := by
  rintro ⟨σ, ⟨hd, -⟩, hK⟩
  rw [oneJob_p] at hd hK
  have c0 : σ 0 0 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)
  have c1 : σ 0 1 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 1)
  have k : completionTime (fun _ _ => 1) σ 0 + 0 ≤ 1 + 0 := hK 0
  have := unit_ne (hd 0 0 1 (by decide))
  omega

/-- `oneJob [d] L` is well formed. -/
private theorem oneJob_wellFormed (d : ℕ) (L : ℕ × ℕ) : WellFormed (oneJob [d] L) := by
  refine ⟨?_, List.cons_ne_nil _ _, ?_, rfl⟩
  · dsimp only [oneJob, StagesWellFormed]; decide
  · dsimp only [oneJob]; decide

/-- The decision problem accepts the encoding of `oneJob [2] (0, 0)`. -/
example : multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec
    (bitEncode (oneJob [2] (0, 0))) = true := by
  simp [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec, bitDecode_bitEncode,
    oneJob_wellFormed, due_two_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob [1] (0, 0)`. -/
example : WellFormed (oneJob [1] (0, 0)) ∧ multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec
    (bitEncode (oneJob [1] (0, 0))) = false :=
  ⟨oneJob_wellFormed _ _, by
    simp [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec, bitDecode_bitEncode,
      due_one_infeasible]⟩

/-- Convention: the bound `(1, 0)` allows lateness `1`, so due date `1` is met. -/
example : MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible (oneJob [1] (1, 0)) :=
  ⟨fun _ s => s, by rw [oneJob_p]; exact two_stage_schedule, by
    rw [oneJob_p]; unfold completionTime; decide⟩

/-- Malformed: no due dates. A missing due date reads as `0` (`getD`), so with the bound
`(5, 0)` the feasibility predicate alone accepts the instance. -/
example : MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible (oneJob [] (5, 0)) ∧
    ¬ WellFormed (oneJob [] (5, 0)) := by
  refine ⟨⟨fun _ s => s, by rw [oneJob_p]; exact two_stage_schedule, by
    rw [oneJob_p]; unfold completionTime; decide⟩, fun h => absurd h.2.2.2 (by decide)⟩

/-- Malformed: a stage machine set naming machine `2` of two. -/
example : ¬ WellFormed (([[0], [2]], [[1, 1]], [2], (0, 0)) :
    MultipurposeOpenShopTwoMachinesMaximumLatenessInstance) :=
  fun h => absurd h.1 (by unfold StagesWellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec [true] = false := by
  have h : bitDecode (α := MultipurposeOpenShopTwoMachinesMaximumLatenessInstance) [true] =
    none := rfl
  simp [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLateness
