/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.MachineLearning.GaleStewartLearning

/-!
# Tests for the learning game being a Gale–Stewart game

On the two-point domain with the two constant concepts, the play labelling the first point
`false` and the second point `true` rules out one concept per round: after zero rounds the
all-`false` concept is still consistent, after one round it remains consistent, while
after two rounds the version space is empty.
The winning play therefore witnesses
`Cslib.MachineLearning.GaleStewartLearning.learnerWins_isFinitelyDecidable` nontrivially,
and a continuation deviating from it after the forced prefix stays winning.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of
Universal Learning*, STOC (2021), arXiv:2011.04483, Section 3.2 and Appendix A.1.
-/

namespace MathlibExtTest.ComputerScience.MachineLearning.GaleStewartLearning

open Cslib.MachineLearning.GaleStewartLearning
open Cslib.MachineLearning.PACLearning

/-- The two constant concepts over a two-point domain. -/
private def H : Set (Bool → Bool) := {fun _ => false, fun _ => true}

/-- A play ruling out the all-`true` concept in round 0 and the all-`false` concept in
round 1. -/
private def p : ℕ → Bool × Bool := fun n =>
  if n = 0 then (false, false) else if n = 1 then (true, true) else (false, false)

/-- After zero rounds, the all-`false` concept is still consistent with the play. -/
private theorem round0_nonempty : (VersionSpace H (fun i : Fin 0 => p i)).Nonempty := by
  refine ⟨(fun _ => false), ?_, ?_⟩
  · simp [H]
  · decide

/-- After one round, the all-`false` concept is still consistent with the play. -/
private theorem round1_nonempty : (VersionSpace H (fun i : Fin 1 => p i)).Nonempty := by
  refine ⟨(fun _ => false), ?_, ?_⟩
  · simp [H]
  · decide

/-- After two rounds, no concept is consistent with the play. -/
private theorem round2_empty : VersionSpace H (fun i : Fin 2 => p i) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro h hh
  simp only [VersionSpace, H, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hh
  obtain ⟨rfl | rfl, hcon⟩ := hh
  · exact absurd (hcon ⟨1, by decide⟩) (by decide)
  · exact absurd (hcon ⟨0, by decide⟩) (by decide)

/-- The play is winning for the learner, with first witness round 2. -/
private theorem p_mem : p ∈ learnerWins H := ⟨2, round2_empty⟩

/-- Finite decidability applied to the concrete winning play. -/
private theorem concrete_decidable :
    ∃ n, ∀ q, (∀ i < n, q i = p i) → q ∈ learnerWins H :=
  learnerWins_isFinitelyDecidable H p p_mem

/-- A continuation deviating from `p` after the forced prefix. -/
private def q (n : ℕ) : ℕ → Bool × Bool := fun i => if i < n then p i else (false, true)

/-- The deviating continuation agrees with `p` on the forced prefix. -/
private theorem q_agrees (n : ℕ) : ∀ i < n, q n i = p i := by
  intro i hi
  simp [q, hi]

/-- The deviating continuation is still winning for the learner. -/
private theorem q_mem (n : ℕ)
    (hn : ∀ q, (∀ i < n, q i = p i) → q ∈ learnerWins H) : q n ∈ learnerWins H :=
  hn _ (q_agrees n)

/-- For a prefix length given by finite decidability, the deviating continuation is still
winning for the learner. -/
private theorem continuation_wins : ∃ n, q n ∈ learnerWins H := by
  obtain ⟨n, hn⟩ := learnerWins_isFinitelyDecidable H p p_mem
  exact ⟨n, q_mem n hn⟩

end MathlibExtTest.ComputerScience.MachineLearning.GaleStewartLearning
