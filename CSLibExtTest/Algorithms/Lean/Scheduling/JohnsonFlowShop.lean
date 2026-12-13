/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Scheduling.JohnsonFlowShop
import Mathlib.Data.Fin.VecNotation
import CSLibExt.Complexity.NPComplete.FlowShopSchedulingDefs

/-! Five distinct jobs exhibit strict improvement, a tied optimum outside Johnson order,
and an interchange hidden by prior work on the second machine. -/

namespace Cslib.Algorithms.Lean.FlowShop.Tests

private def A : Fin 5 → ℕ := ![5,2,4,1,3]
private def B : Fin 5 → ℕ := ![1,6,2,4,3]
private def input : List (Fin 5) := [0,1,2,3,4]
private def optimum : List (Fin 5) := [3,1,4,2,0]

-- Job 4 has equal times and belongs to the early group. The last two are late jobs.
private theorem sorted_jobs : schedule A B input = optimum := by
  obtain ⟨perm, sorted, _⟩ := schedule_spec A B input
  apply List.Perm.eq_of_pairwise _ sorted (show optimum.Pairwise (Before A B) by decide)
    (perm.trans (show input.Perm optimum by decide))
  have antisymm : ∀ i j : Fin 5, Before A B i j → Before A B j i → i = j := by decide
  exact fun i j _ _ => antisymm i j

example : makespan A B input = 22 ∧ finish A B (0,0) optimum = (15,17) := by decide

-- This is an actual minimum over every legal permutation timing, not just a check
-- of a better order against a single worse one.
example : IsLeast {z : ℕ | ∃ l : List (Fin 5), l.Perm input ∧
    ∃ f : ℕ × ℕ, Timed A B (0,0) l f ∧ f.2 = z} 17 := by
  have h := (schedule_spec A B input).2.2
  rw [sorted_jobs] at h; exact h

-- The rule is sufficient, not necessary: jobs 0 and 4 are out of Johnson order,
-- yet this permutation also achieves 17. The reverse computation has the same cost.
example : ¬ [3,1,0,4,2].Pairwise (Before A B) ∧ makespan A B [3,1,0,4,2] = 17 ∧
    makespan B A [0,2,4,1,3] = 17 := by decide

-- The strict local improvement (7 vs 10) may become a tie in a busy context.
example : makespan A B [3,0] = 7 ∧ makespan A B [0,3] = 10 ∧
    finish A B (0,20) [3,0] = (6,25) ∧ finish A B (0,20) [0,3] = (6,25) := by decide

-- Jobs can intentionally idle, but cannot start B before A has finished.
example : Timed A B (0,0) [3] (2,9) ∧ ¬Timed A B (0,0) [3] (1,4) := by
  refine ⟨.cons (u := (2,9)) (by decide) (by decide) (.nil _), ?_⟩
  intro h; have le := ((finish_isLeast A B (0,0) [3]).2 h).2
  exact (by decide : ¬(finish A B (0,0) [3]).2 ≤ 4) le

-- Different job identifiers can tie on the early A key and on the late B key.
-- Swapping both tied pairs preserves optimality, not just the multiset of durations.
private def tieA : Fin 4 → ℕ := ![1,1,4,3]
private def tieB : Fin 4 → ℕ := ![2,5,1,1]
example : [0,1,2,3].Pairwise (Before tieA tieB) ∧ [1,0,3,2].Pairwise (Before tieA tieB) ∧
    makespan tieA tieB [0,1,2,3] = makespan tieA tieB [1,0,3,2] := by decide

-- Zero times, equal keys and repeated occurrences are permitted, including empty input.
example : makespan (fun _ : Unit => 0) (fun _ => 0) [(),()] = 0 ∧
    schedule (fun _ : Unit => 0) (fun _ => 0) [(),()] = [(),()] ∧
    finish A B (2,7) [] = (2,7) := by
  refine ⟨rfl, ?_, rfl⟩
  unfold schedule
  apply List.mergeSort_of_pairwise
  decide

-- Read the same two processing times from the deadline model. Its feasibility predicate does
-- not require a common permutation; the concrete start times below witness feasibility only.
open MetaMathlibExt.Complexity.NPComplete.FlowShopScheduling in
example : let I : FlowShopSchedulingInstance := (2, [[5,1],[2,6],[4,2],[1,4],[3,3]], 17)
    WellFormed I ∧ (∀ j : Fin 5, len I 0 j = A j ∧ len I 1 j = B j) ∧
      makespan A B (schedule A B input) = I.2.2 ∧ FlowShopSchedulingFeasible I := by
  intro I
  refine ⟨by unfold WellFormed; decide +revert, by decide +revert, ?_, ?_⟩
  · rw [sorted_jobs]; decide +revert
  · refine ⟨fun p j => if p.val = 0 then ![10,1,6,0,3] j else ![16,5,14,1,11] j,
      ?_, ?_, ?_⟩ <;> decide +revert

end Cslib.Algorithms.Lean.FlowShop.Tests
