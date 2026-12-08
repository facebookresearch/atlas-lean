/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTournamentsDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open FeedbackVertexSetDirectedDegreeTwo (FeedbackVertexSetDirectedInstance SimpleArcs
  FeedbackVertexSetDirectedFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : FeedbackVertexSetDirectedInstance) :
    feedbackVertexSetTournamentsDec (bitEncode i) = true ↔ WellFormed i ∧ FeedbackVertexSetDirectedFeasible i := by
  simp [feedbackVertexSetTournamentsDec, bitDecode_bitEncode]

/-- Taking every vertex into the set meets every directed cycle. -/
private theorem feasible_one (as : List (ℕ × ℕ)) : FeedbackVertexSetDirectedFeasible ((1, as, 1) : FeedbackVertexSetDirectedInstance) :=
  ⟨Finset.univ, by simp, fun _ _ _ => ⟨0, Finset.mem_univ _⟩⟩

/-- One vertex is a tournament, and it is accepted with the bound `1`. -/
example :
    feedbackVertexSetTournamentsDec (bitEncode ((1, [], 1) : FeedbackVertexSetDirectedInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold SimpleArcs; decide, fun u hu v hv h => by omega, by decide, by decide⟩,
    feasible_one _⟩

/-- The arc `0 → 1` makes a tournament on two vertices; adding `1 → 0` does not. -/
example :
    IsTournament ((2, [(0, 1)], 1) : FeedbackVertexSetDirectedInstance) ∧
      ¬ IsTournament ((2, [(0, 1), (1, 0)], 1) : FeedbackVertexSetDirectedInstance) := by
  refine ⟨fun u hu v hv h => ?_, fun h => absurd (h 0 (by decide) 1 (by decide) (by decide))
    (by decide)⟩
  interval_cases u <;> interval_cases v <;> simp_all

/-- Opposite arcs are malformed here, although one vertex meets their 2-cycle. -/
example :
    FeedbackVertexSetDirectedFeasible
        ((2, [(0, 1), (1, 0)], 1) : FeedbackVertexSetDirectedInstance) ∧
      feedbackVertexSetTournamentsDec
        (bitEncode ((2, [(0, 1), (1, 0)], 1) : FeedbackVertexSetDirectedInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : FeedbackVertexSetDirectedInstance) :=
    fun h => absurd (h.2.1 0 (by decide) 1 (by decide) (by decide)) (by decide)
  refine ⟨⟨{0}, by simp, fun m f hf => ?_⟩,
    by simp [feedbackVertexSetTournamentsDec, bitDecode_bitEncode, hw]⟩
  by_contra hno
  simp only [not_exists, Finset.mem_singleton] at hno
  have h1 : ∀ j, f j = 1 := fun j => by
    have := hno j
    revert this
    generalize f j = x
    fin_cases x <;> simp
  have := hf.2 0
  rw [h1, h1] at this
  simp [FeedbackVertexSetDirectedDegreeTwo.Arc] at this

/-- A lone continuation bit is a truncated instance encoding. -/
example : feedbackVertexSetTournamentsDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetDirectedInstance) [true] = none := rfl
  simp [feedbackVertexSetTournamentsDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments
