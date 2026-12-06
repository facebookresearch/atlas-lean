/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTime

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime
  (SchedulingToMinimizeWeightedCompletionTimeInstance Task taskLength weight)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SchedulingToMinimizeWeightedCompletionTimeInstance) :
    preemptiveWeightedCompletionTimeDec (bitEncode i) = true ↔
      SchedulingToMinimizeWeightedCompletionTime.WellFormed i ∧
        PreemptiveWeightedCompletionTimeFeasible i := by
  simp [preemptiveWeightedCompletionTimeDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := SchedulingToMinimizeWeightedCompletionTimeInstance

/-- If every piece ends by `H` and at most `m` pieces run at each time before `H`, at most `m` run
at every time. -/
private theorem running_le (i : Inst) (pieces : Task i → List (ℕ × ℕ)) (H : ℕ)
    (hH : ∀ t, ∀ p ∈ pieces t, p.1 + p.2 ≤ H) (hsmall : ∀ u < H, runningPieces i pieces u ≤ i.1) :
    ∀ u, runningPieces i pieces u ≤ i.1 := by
  intro u
  by_cases hu : u < H
  · exact hsmall u hu
  · have : runningPieces i pieces u = 0 := by
      unfold runningPieces
      refine Finset.sum_eq_zero fun t _ => List.countP_eq_zero.2 fun p hp hc => ?_
      have := hH t p hp
      simp only [decide_eq_true_eq] at hc
      omega
    omega

/-- In a chain of pieces, each starting after the previous one ends, the start of the first piece
plus the total length is at most the end of the last piece. -/
private theorem chain_end : ∀ (a : ℕ × ℕ) (rest : List (ℕ × ℕ)),
    (a :: rest).IsChain (fun p q => p.1 + p.2 ≤ q.1) → ∀ p, (a :: rest).getLast? = some p →
      a.1 + ((a :: rest).map Prod.snd).sum ≤ p.1 + p.2
  | a, [], _, p, hp => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hp
    subst hp
    simp
  | a, b :: rest, h, p, hp => by
    rw [List.isChain_cons_cons] at h
    have ih := chain_end b rest h.2 p (by simpa using hp)
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have := h.1
    omega

/-- A task ends no earlier than its length. -/
private theorem length_le_completion (i : Inst) (pieces : Task i → List (ℕ × ℕ))
    (h : IsPreemptiveSubdivision i pieces) (t : Task i) :
    taskLength i t ≤ completionTime i pieces t := by
  obtain ⟨-, hsum, hchain⟩ := h t
  unfold completionTime
  rcases hp : pieces t with _ | ⟨a, rest⟩
  · rw [hp] at hsum
    simp at hsum
    omega
  · rw [hp] at hsum hchain
    obtain ⟨q, hq⟩ : ∃ q, (a :: rest).getLast? = some q :=
      ⟨(a :: rest).getLast (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast _⟩
    have := chain_end a rest hchain q hq
    rw [hq]
    simp only [Option.map_some, Option.getD_some]
    omega

/-- One processor, two tasks of length `1` and weight `1`, and bound `3`. -/
private abbrev two : Inst := (1, [(1, 1), (1, 1)], 3)

/-- One processor, one task of length `2` and weight `1`, and bound `1`. -/
private abbrev long : Inst := (1, [(2, 1)], 1)

/-- Each task in one piece, at times `0` and `1`, completing at `1` and `2`. -/
private def twoPieces : Task two → List (ℕ × ℕ) := fun t => [((t : ℕ), 1)]

/-- The completion times of `twoPieces` are the ends of the single pieces. -/
example : completionTime two twoPieces 0 = 1 ∧ completionTime two twoPieces 1 = 2 := by decide

/-- A task with no pieces has completion time `0`, the `getD` default. -/
example : completionTime two (fun _ => []) 0 = 0 := rfl

/-- The pieces of `twoPieces` give weighted completion `1 + 2 = 3`. -/
private theorem two_feasible : PreemptiveWeightedCompletionTimeFeasible two :=
  ⟨twoPieces, by unfold IsPreemptiveSubdivision twoPieces; decide,
    running_le _ _ 2 (by unfold twoPieces; decide) (by decide), by decide⟩

/-- The decision problem accepts `two`. -/
example : preemptiveWeightedCompletionTimeDec (bitEncode two) = true := by
  have hw : SchedulingToMinimizeWeightedCompletionTime.WellFormed two :=
    by unfold SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide
  simp [preemptiveWeightedCompletionTimeDec, bitDecode_bitEncode, hw, two_feasible]

/-- The task of length `2` completes at time `2` or later however it is split, above the bound
`1`. -/
private theorem long_infeasible : ¬ PreemptiveWeightedCompletionTimeFeasible long := by
  rintro ⟨pieces, hsub, -, hsum⟩
  have h := length_le_completion long pieces hsub 0
  have e : taskLength long 0 = 2 ∧ weight long 0 = 1 := by decide
  change ∑ t : Fin 1, completionTime long pieces t * weight long t ≤ 1 at hsum
  simp only [Fin.sum_univ_one] at hsum
  rw [e.2] at hsum
  omega

/-- It rejects the well-formed instance `long`. -/
example : preemptiveWeightedCompletionTimeDec (bitEncode long) = false := by
  have hw : SchedulingToMinimizeWeightedCompletionTime.WellFormed long :=
    by unfold SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide
  simp [preemptiveWeightedCompletionTimeDec, bitDecode_bitEncode, hw, long_infeasible]

/-- A task of length `0` needs no pieces and completes at `0`, so the instance is feasible, but it
is malformed. -/
example : PreemptiveWeightedCompletionTimeFeasible ((1, [(0, 1)], 1) : Inst) ∧
    ¬ SchedulingToMinimizeWeightedCompletionTime.WellFormed ((1, [(0, 1)], 1) : Inst) := by
  refine ⟨⟨fun _ => [], by unfold IsPreemptiveSubdivision; decide,
    running_le _ _ 0 (by simp) (by decide), by decide⟩, ?_⟩
  unfold SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : preemptiveWeightedCompletionTimeDec [true] = false := by
  have h : bitDecode (α := SchedulingToMinimizeWeightedCompletionTimeInstance) [true] = none := rfl
  simp [preemptiveWeightedCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTime
