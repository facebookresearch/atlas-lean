/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage
  processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeFlowShopThreeJobsInstance) :
    multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskOpenShopTwoMachinesTotalCompletionFeasible i := by
  simp [multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec, bitDecode_bitEncode]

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

/-- Two machines, stages using machine `0` and machine `1`, one job of two unit operations,
and the bound `K`. -/
private abbrev oneJob (K : ℕ) : MultipurposeFlowShopThreeJobsInstance :=
  (2, [[0], [1]], [[1, 1]], K)

/-- Every processing time of `oneJob K` is `1`, for the bounds used here. -/
private theorem oneJob_p (K : ℕ) (hK : K = 1 ∨ K = 2) :
    processingTime (oneJob K) = fun _ _ => 1 := by
  rcases hK with rfl | rfl <;> funext j s <;> revert j s <;> decide

/-- The two operations one after the other: completion time `2`. -/
private theorem two_feasible :
    MultiprocessorTaskOpenShopTwoMachinesTotalCompletionFeasible (oneJob 2) :=
  ⟨fun _ s => s, by rw [oneJob_p 2 (by decide)]; exact two_stage_schedule, by
    rw [oneJob_p 2 (by decide)]; unfold completionTime; decide⟩

/-- The two operations of the job may not overlap, so it completes at `2` or later. -/
private theorem one_infeasible :
    ¬ MultiprocessorTaskOpenShopTwoMachinesTotalCompletionFeasible (oneJob 1) := by
  rintro ⟨σ, ⟨hd, -⟩, hs⟩
  rw [oneJob_p 1 (by decide)] at hd hs
  have c := (Finset.single_le_sum (f := fun j => completionTime (fun _ _ => 1) σ j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)).trans hs
  have c0 : σ 0 0 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)
  have c1 : σ 0 1 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 1)
  have := unit_ne (hd 0 0 1 (by decide))
  change _ ≤ 1 at c
  omega

/-- The decision problem accepts the encoding of `oneJob 2`. -/
example :
    multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec (bitEncode (oneJob 2)) = true := by
  have hw : WellFormed (oneJob 2) := by unfold WellFormed StagesWellFormed; decide
  simp [multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec, bitDecode_bitEncode, hw,
    two_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob 1`. -/
example : WellFormed (oneJob 1) ∧
    multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec (bitEncode (oneJob 1)) = false := by
  refine ⟨by unfold WellFormed StagesWellFormed; decide, ?_⟩
  simp [multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec, bitDecode_bitEncode,
    one_infeasible]

/-- Malformed: three machines. The feasibility predicate does not read the machine count and
accepts the instance; `WellFormed` requires two. -/
example :
    MultiprocessorTaskOpenShopTwoMachinesTotalCompletionFeasible (3, [[0], [1]], [[1, 1]], 2) ∧
    ¬ WellFormed ((3, [[0], [1]], [[1, 1]], 2) : MultipurposeFlowShopThreeJobsInstance) := by
  refine ⟨two_feasible, fun h => absurd h.1 (by decide)⟩

/-- Malformed: no jobs. -/
example : ¬ WellFormed ((2, [[0], [1]], [], 0) : MultipurposeFlowShopThreeJobsInstance) :=
  fun h => absurd h.2.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec [true] = false := by
  have h : bitDecode (α := MultipurposeFlowShopThreeJobsInstance) [true] = none := rfl
  simp [multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion
