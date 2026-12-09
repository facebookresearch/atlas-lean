/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UetUctSchedulingDefs

namespace MetaMathlibExt.Complexity.NPComplete.UetUctScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two processors and three unit tasks, task `0` an immediate predecessor of tasks `1` and `2`;
bound `d`. -/
private abbrev fork (d : ℕ) : UetUctSchedulingInstance := (2, [1, 1, 1], [(0, 1), (0, 2)], d)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : UetUctSchedulingInstance) :
    uetUctSchedulingDec (bitEncode i) = true ↔ WellFormed i ∧ UetUctSchedulingFeasible i := by
  simp [uetUctSchedulingDec, bitDecode_bitEncode]

/-- The fork is acyclic: every arc leaves task `0` and none enters it. -/
private theorem fork_wellFormed (d : ℕ) : WellFormed (fork d) := by
  refine ⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, ?_⟩
  have harc : ∀ a b, Arc (fork d) a b → (a : ℕ) = 0 ∧ (b : ℕ) ≠ 0 := by
    unfold Arc; dsimp only; decide
  have htrans : ∀ a b, Relation.TransGen (Arc (fork d)) a b → (a : ℕ) = 0 ∧ (b : ℕ) ≠ 0 := by
    intro a b h
    induction h with
    | single h => exact harc _ _ h
    | tail _ h ih => exact absurd (harc _ _ h).1 ih.2
  intro j h
  have := htrans j j h
  omega

/-- Communication delay: task `0` at time `0`, task `1` after it on the same processor at time
`1`, and task `2` on the other processor only at time `2`. -/
private theorem fork_three_feasible : UetUctSchedulingFeasible (fork 3) :=
  ⟨fun j => j.1, fun j => if j.1 = 2 then 1 else 0, by decide, by unfold Arc; decide,
    by unfold Arc; decide, by decide⟩

/-- Bound `2` puts tasks `1` and `2` at time `1`; the delay forces both onto task `0`'s
processor, where they collide. -/
private theorem fork_two_infeasible : ¬ UetUctSchedulingFeasible (fork 2) := by
  rintro ⟨S, P, hdis, hsame, hdiff, hd⟩
  have d0 := hd ⟨0, by decide⟩
  have d1 := hd ⟨1, by decide⟩
  have d2 := hd ⟨2, by decide⟩
  change S _ + 1 ≤ 2 at d0
  change S _ + 1 ≤ 2 at d1
  change S _ + 1 ≤ 2 at d2
  have e1 : P ⟨0, by decide⟩ = P ⟨1, by decide⟩ := by
    by_contra h
    have := hdiff ⟨0, by decide⟩ ⟨1, by decide⟩ (by unfold Arc; decide) h
    omega
  have e2 : P ⟨0, by decide⟩ = P ⟨2, by decide⟩ := by
    by_contra h
    have := hdiff ⟨0, by decide⟩ ⟨2, by decide⟩ (by unfold Arc; decide) h
    omega
  have s1 := hsame ⟨0, by decide⟩ ⟨1, by decide⟩ (by unfold Arc; decide) e1
  have s2 := hsame ⟨0, by decide⟩ ⟨2, by decide⟩ (by unfold Arc; decide) e2
  exact hdis ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (e1.symm.trans e2) (by omega)

/-- On different processors an arc needs a gap: tasks `0` and `1` at times `0` and `1` on
different processors break the third condition. -/
example : ¬ ∀ j k, Arc (fork 3) j k →
    (fun j : Fin 3 => if j.1 = 1 then (1 : Fin 2) else 0) j ≠
      (fun j : Fin 3 => if j.1 = 1 then (1 : Fin 2) else 0) k →
    (fun j : Fin 3 => j.1) j + 1 + 1 ≤ (fun j : Fin 3 => j.1) k := by
  unfold Arc; decide

/-- The decision problem accepts the encoding of `fork 3`. -/
example : uetUctSchedulingDec (bitEncode (fork 3)) = true := by
  simp [uetUctSchedulingDec, bitDecode_bitEncode, fork_wellFormed, fork_three_feasible]

/-- It rejects the encoding of the well-formed instance `fork 2`. -/
example : WellFormed (fork 2) ∧ uetUctSchedulingDec (bitEncode (fork 2)) = false :=
  ⟨fork_wellFormed 2, by simp [uetUctSchedulingDec, bitDecode_bitEncode, fork_two_infeasible]⟩

/-- Malformed but feasible: a task of length `2` is still treated as a unit task by the
schedule, and the decision problem rejects it only through `WellFormed`. -/
example : UetUctSchedulingFeasible (1, [2], [], 1) ∧
    uetUctSchedulingDec (bitEncode ((1, [2], [], 1) : UetUctSchedulingInstance)) = false := by
  have hw : ¬ WellFormed ((1, [2], [], 1) : UetUctSchedulingInstance) := by
    unfold WellFormed; rintro ⟨-, h, -⟩; exact absurd (h 2 (by decide)) (by decide)
  refine ⟨⟨fun _ => 0, fun _ => 0, by decide, by unfold Arc; decide, by unfold Arc; decide,
    by decide⟩, ?_⟩
  simp [uetUctSchedulingDec, bitDecode_bitEncode, hw]

/-- Malformed: no processors, an arc naming a missing task, or a cycle. -/
example : ¬ WellFormed ((0, [], [], 1) : UetUctSchedulingInstance) ∧
    ¬ WellFormed ((1, [1], [(0, 1)], 1) : UetUctSchedulingInstance) ∧
    ¬ WellFormed ((1, [1], [(0, 0)], 1) : UetUctSchedulingInstance) := by
  refine ⟨fun h => absurd h.1 (by decide), fun h => absurd (h.2.2.1 (0, 1) (by decide)).2
    (by decide), fun h => h.2.2.2 ⟨0, by decide⟩ (.single (by unfold Arc; decide))⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : uetUctSchedulingDec [true] = false := by
  have h : bitDecode (α := UetUctSchedulingInstance) [true] = none := rfl
  simp [uetUctSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.UetUctScheduling
