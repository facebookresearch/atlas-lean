/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLatenessDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeOpenShopTwoMachinesMaximumLatenessInstance) :
    multipurposeOpenShopTwoMachinesMaximumLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeOpenShopTwoMachinesMaximumLatenessFeasible i := by
  simp [multipurposeOpenShopTwoMachinesMaximumLatenessDec, bitDecode_bitEncode]

/-- Two unit intervals with no common point start at different times. -/
private theorem unit_ne {x y : ℕ} (h : Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1))) :
    x ≠ y := fun e =>
  Finset.disjoint_left.mp h (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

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

/-- The two operations one after the other, each on its own machine. -/
private theorem sched : IsMPMOpenShopSchedule (n := 1) 2 [[0], [1]] (fun _ _ => 1)
    (fun _ s => s) (fun _ s => Fin.cast rfl s) := by
  unfold IsMPMOpenShopSchedule; decide

/-- With due date `2` the job completing at `2` is on time. -/
private theorem due_two_feasible :
    MultipurposeOpenShopTwoMachinesMaximumLatenessFeasible (oneJob [2] (0, 0)) :=
  ⟨fun _ s => s, fun _ s => Fin.cast rfl s, by rw [oneJob_p]; exact sched, by
    rw [oneJob_p]; unfold completionTime; decide⟩

/-- The two operations of the job may not overlap, so it completes at `2` or later, after its
due date `1`. -/
private theorem due_one_infeasible :
    ¬ MultipurposeOpenShopTwoMachinesMaximumLatenessFeasible (oneJob [1] (0, 0)) := by
  rintro ⟨σ, a, ⟨-, hd, -⟩, hK⟩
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
  refine ⟨?_, ?_, List.cons_ne_nil _ _, ?_, rfl⟩
  · dsimp only [oneJob, StagesWellFormed]; decide
  · dsimp only [oneJob]; decide
  · dsimp only [oneJob]; decide

/-- The decision problem accepts the encoding of `oneJob [2] (0, 0)`. -/
example : multipurposeOpenShopTwoMachinesMaximumLatenessDec (bitEncode (oneJob [2] (0, 0))) =
    true := by
  simp [multipurposeOpenShopTwoMachinesMaximumLatenessDec, bitDecode_bitEncode,
    oneJob_wellFormed, due_two_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob [1] (0, 0)`. -/
example : WellFormed (oneJob [1] (0, 0)) ∧
    multipurposeOpenShopTwoMachinesMaximumLatenessDec (bitEncode (oneJob [1] (0, 0))) = false :=
  ⟨oneJob_wellFormed _ _, by
    simp [multipurposeOpenShopTwoMachinesMaximumLatenessDec, bitDecode_bitEncode,
      due_one_infeasible]⟩

/-- Convention: the bound `(1, 0)` allows lateness `1`, so due date `1` is met. -/
example : MultipurposeOpenShopTwoMachinesMaximumLatenessFeasible (oneJob [1] (1, 0)) :=
  ⟨fun _ s => s, fun _ s => Fin.cast rfl s, by rw [oneJob_p]; exact sched, by
    rw [oneJob_p]; unfold completionTime; decide⟩

/-- Malformed: no due dates. A missing due date reads as `0` (`getD`), so with the bound
`(5, 0)` the feasibility predicate alone accepts the instance. -/
example : MultipurposeOpenShopTwoMachinesMaximumLatenessFeasible (oneJob [] (5, 0)) ∧
    ¬ WellFormed (oneJob [] (5, 0)) :=
  ⟨⟨fun _ s => s, fun _ s => Fin.cast rfl s, by rw [oneJob_p]; exact sched, by
    rw [oneJob_p]; unfold completionTime; decide⟩, fun h => absurd h.2.2.2.2 (by decide)⟩

/-- Malformed: an empty machine set. -/
example : ¬ WellFormed (([[0], []], [[1, 1]], [2], (0, 0)) :
    MultipurposeOpenShopTwoMachinesMaximumLatenessInstance) :=
  fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeOpenShopTwoMachinesMaximumLatenessDec [true] = false := by
  have h : bitDecode (α := MultipurposeOpenShopTwoMachinesMaximumLatenessInstance) [true] =
      none := rfl
  simp [multipurposeOpenShopTwoMachinesMaximumLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness
