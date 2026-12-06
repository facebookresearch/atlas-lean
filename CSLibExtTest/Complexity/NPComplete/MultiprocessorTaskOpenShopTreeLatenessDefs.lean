/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopPrecedenceSchedule)
open MultiprocessorTaskFlowShopTreeLateness
  (MultiprocessorTaskFlowShopTreeLatenessInstance dueDate bound WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultiprocessorTaskFlowShopTreeLatenessInstance) :
    multiprocessorTaskOpenShopTreeLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskOpenShopTreeLatenessFeasible i := by
  simp [multiprocessorTaskOpenShopTreeLatenessDec, bitDecode_bitEncode]

/-- No pairs give no precedence cycle. -/
private theorem precWellFormed_nil (n : ℕ) : UnitFlowShopPrecedenceMakespan.PrecWellFormed n [] :=
  ⟨by simp, fun j h => by
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    simp [UnitFlowShopPrecedenceMakespan.Prec] at hc⟩

/-- No pairs form a tree. -/
private theorem tree_nil (n : ℕ) : MultiprocessorTaskFlowShopTreeLateness.IsTreePrecedence n [] :=
  Or.inl fun j a b h _ => by
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h.1
    simp [UnitFlowShopPrecedenceMakespan.Prec] at hc

/-- One unit job using machine `0`, with due date `d` and lateness bound `L`. -/
private abbrev one (d L : ℕ × ℕ) : MultiprocessorTaskFlowShopTreeLatenessInstance :=
  (1, [[0]], [([1], d)], [], L)

/-- `one d L` is well formed. -/
private theorem one_wellFormed (d L : ℕ × ℕ) : WellFormed (one d L) := by
  refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, precWellFormed_nil 1, tree_nil 1⟩
  · dsimp only [one, MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed]; decide
  · dsimp only [one]; decide
  · dsimp only [one, UnitFlowShopPrecedenceMakespan.UnitJobs]; simp

/-- The single schedule `σ = 0` of one unit job. -/
private theorem one_schedule :
    IsMPTOpenShopPrecedenceSchedule (n := 1) [[0]] [] (fun _ _ => 0) := by
  have hs : ∀ x y : Fin [[0]].length, x = y := by decide
  have hj : ∀ x y : Fin 1, x = y := by decide
  refine ⟨⟨fun i s s' h => absurd (hs s s') h, fun i s i' s' h _ => absurd (by
    rw [hj i i', hs s s']) h⟩, fun i k hp => by simp [UnitFlowShopPrecedenceMakespan.Prec] at hp⟩

/-- With due date `1` the job completing at `1` is on time. -/
private theorem due_one_feasible :
    MultiprocessorTaskOpenShopTreeLatenessFeasible (one (1, 0) (0, 0)) :=
  ⟨fun _ _ => 0, one_schedule, by unfold completionTime dueDate bound; decide⟩

/-- With due date `0` the job completes at `1` or later, lateness at least `1 > 0`. -/
private theorem due_zero_infeasible :
    ¬ MultiprocessorTaskOpenShopTreeLatenessFeasible (one (0, 0) (0, 0)) := by
  rintro ⟨σ, -, hK⟩
  have c0 : σ 0 0 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)
  have h := hK 0
  simp only [dueDate, bound] at h
  change (completionTime (fun _ _ => 1) σ 0 : ℤ) - ((0 : ℕ) - (0 : ℕ) : ℤ) ≤ (0 : ℕ) - (0 : ℕ) at h
  omega

/-- The decision problem accepts the encoding of `one (1, 0) (0, 0)`. -/
example : multiprocessorTaskOpenShopTreeLatenessDec (bitEncode (one (1, 0) (0, 0))) = true := by
  simp [multiprocessorTaskOpenShopTreeLatenessDec, bitDecode_bitEncode, one_wellFormed,
    due_one_feasible]

/-- It rejects the encoding of the well-formed instance `one (0, 0) (0, 0)`. -/
example : WellFormed (one (0, 0) (0, 0)) ∧
    multiprocessorTaskOpenShopTreeLatenessDec (bitEncode (one (0, 0) (0, 0))) = false :=
  ⟨one_wellFormed _ _, by
    simp [multiprocessorTaskOpenShopTreeLatenessDec, bitDecode_bitEncode, due_zero_infeasible]⟩

/-- A multiprocessor task uses all its machines at once: the operation of job `0` on the stage
using machines `0, 1` and that of job `1` on the stage using machines `1, 2` share machine `1`,
so they may not both start at `0`. -/
example : ¬ MultiprocessorTaskOpenShopPrecedenceMakespan.IsMPTOpenShopSchedule (n := 2)
    [[0, 1], [1, 2]] (fun _ _ => 1) (fun j s => if (j : ℕ) = (s : ℕ) then 0 else 1) := by
  intro h
  exact absurd (h.2 0 0 1 1 (by decide) ⟨1, by decide, by decide⟩) (by decide)

/-- Convention: due date `(2, 0) = 2` and bound `(0, 1) = -1` accept lateness `1 - 2 = -1`. -/
example : MultiprocessorTaskOpenShopTreeLatenessFeasible (one (2, 0) (0, 1)) :=
  ⟨fun _ _ => 0, one_schedule, by unfold completionTime dueDate bound; decide⟩

/-- Malformed: no jobs. The feasibility predicate holds vacuously; `WellFormed` rejects it. -/
example : MultiprocessorTaskOpenShopTreeLatenessFeasible (1, [[0]], [], [], (0, 0)) ∧
    ¬ WellFormed ((1, [[0]], [], [], (0, 0)) : MultiprocessorTaskFlowShopTreeLatenessInstance) := by
  refine ⟨⟨fun j => j.elim0, ⟨⟨fun j => j.elim0, fun j => j.elim0⟩, fun j => j.elim0⟩,
    fun j => j.elim0⟩, fun h => h.1 rfl⟩

/-- Malformed: a processing time `2`. The feasibility predicate uses unit times. -/
example : MultiprocessorTaskOpenShopTreeLatenessFeasible (1, [[0]], [([2], (1, 0))], [], (0, 0)) ∧
    ¬ WellFormed ((1, [[0]], [([2], (1, 0))], [], (0, 0)) :
      MultiprocessorTaskFlowShopTreeLatenessInstance) := by
  refine ⟨⟨fun _ _ => 0, one_schedule, by unfold completionTime dueDate bound; decide⟩,
    fun h => absurd h.2.2.2.1 ?_⟩
  unfold UnitFlowShopPrecedenceMakespan.UnitJobs; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskOpenShopTreeLatenessDec [true] = false := by
  have h : bitDecode (α := MultiprocessorTaskFlowShopTreeLatenessInstance) [true] = none := rfl
  simp [multiprocessorTaskOpenShopTreeLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness
