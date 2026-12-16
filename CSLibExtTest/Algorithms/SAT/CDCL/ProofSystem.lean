/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.CDCL.ProofSystem

namespace CslibExtTest.Algorithms.SAT.CDCL.ProofSystem

open Cslib.Logic.LegacyPL Cslib.Algorithms.SAT.CDCL Cslib.Algorithms.SAT.CDCL.ProofSystem

private def a : Nat × Bool := (0, true)
private def na : Nat × Bool := (0, false)
private def b : Nat × Bool := (1, true)
private def nb : Nat × Bool := (1, false)

-- A pending propagation cannot outrank an already available conflict.
example : ¬ NaturalExtension ([[], [a]] : CNF) [] [.propagated a [a]] := by
  intro h
  cases h with
  | propagate _ _ _ hconflict =>
    exact hconflict ⟨[], by simp [ConflictAntecedent]⟩

-- An initially available unit cannot be skipped by a decision.
example : ¬ NaturalExtension ([[a], [b]] : CNF) [] [.decided b] := by
  intro h
  cases h with
  | decide _ _ _ _ hunit =>
    exact hunit ⟨[a], by simp, a, by simp [UnitAfter, Assigns]⟩

private def F : CNF := [[na,b], [na,nb], [a,b], [a,nb]]
private def line₁ : LearningLine :=
  ⟨⟨[.propagated b [na,b], .decided a], some [na,nb]⟩, [na,na], 1⟩
private def later : CNF := F ++ [line₁.learned]
private def line₂ : LearningLine :=
  ⟨⟨[.propagated b [a,b], .propagated na [na,na]], some [a,nb]⟩, [], 2⟩

private lemma no_conflict_of_unfalsified {db : CNF} {t : List TrailEntry}
    (h : ∀ C ∈ db, ∃ l ∈ C, ¬ Falsifies t l) : ¬ ConflictAvailable db t := by
  rintro ⟨C, hm, hf⟩
  obtain ⟨l, hl, hnf⟩ := h C hm
  exact hnf (hf l hl)

private lemma unit_pair {t : List TrailEntry} {r l : Nat × Bool}
    (hf : Falsifies t r) (hu : ¬ Assigns t l.1) : UnitAfter t l [r,l] := by
  refine ⟨by simp, hu, ?_⟩
  intro k hk hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact hf
  · exact (hn rfl).elim

private lemma no_unit_pair_empty {l r k : Nat × Bool} (hne : l ≠ r) :
    ¬ UnitAfter [] k [l,r] := by
  intro h
  have hk : k = l ∨ k = r := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using h.1
  rcases hk with rfl | rfl
  · exact List.not_mem_nil (h.2.2 r (by simp) hne.symm)
  · exact List.not_mem_nil (h.2.2 l (by simp) hne)

private lemma no_unit_first : ¬ UnitAvailable F [] := by
  rintro ⟨C, hC, l, hu⟩
  simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl <;> exact no_unit_pair_empty (by decide) hu

private lemma no_conflict_first {t : List TrailEntry}
    (hb : ¬ Falsifies t b) (hnb : ¬ Falsifies t nb) : ¬ ConflictAvailable F t := by
  apply no_conflict_of_unfalsified
  intro C hC
  simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact ⟨b, by simp, hb⟩
  · exact ⟨nb, by simp, hnb⟩
  · exact ⟨b, by simp, hb⟩
  · exact ⟨nb, by simp, hnb⟩

private lemma no_conflict_later {t : List TrailEntry} (hb : ¬ Falsifies t b)
    (hnb : ¬ Falsifies t nb) (ha : ¬ Falsifies t na) : ¬ ConflictAvailable later t := by
  rintro ⟨C, hC, hf⟩
  change C ∈ F ++ [[na,na]] at hC
  rcases List.mem_append.mp hC with h₁ | h₂
  · exact no_conflict_first hb hnb ⟨C,h₁,hf⟩
  · obtain rfl := List.mem_singleton.mp h₂
    exact ha (hf na (by simp))

private lemma first_natural : line₁.trail.Natural F := by
  constructor
  · apply NaturalExtension.propagate
    · exact .decide .retain (by decide) (by decide) (no_conflict_first (by decide) (by decide))
        no_unit_first
    · decide
    · exact unit_pair (by decide) (by decide)
    · exact no_conflict_first (by decide) (by decide)
  · refine ⟨by decide, ?_⟩
    intro l hl
    change l ∈ [na,nb] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> decide

private lemma first_learned : line₁.Justified F := by
  refine ⟨⟨.cons (.cons .nil (.decide (by decide) (by decide)))
    (.propagate (by decide) (unit_pair (by decide) (by decide))), first_natural.2⟩,
    [na,nb], rfl, ?_⟩
  decide

private lemma unit_duplicate : UnitAfter [] na [na,na] := by
  simp [UnitAfter, Assigns]

private lemma second_natural : NaturalExtension later [] line₂.trail.entries := by
  apply NaturalExtension.propagate
  · exact .propagate .retain (by decide) unit_duplicate
      (no_conflict_later (by decide) (by decide) (by decide))
  · decide
  · exact unit_pair (by decide) (by decide)
  · exact no_conflict_later (by decide) (by decide) (by decide)

private lemma second_learned : line₂.Justified later := by
  refine ⟨⟨.cons (.cons .nil (.propagate (by decide) unit_duplicate))
    (.propagate (by decide) (unit_pair (by decide) (by decide))), ⟨by decide, ?_⟩⟩,
    [a,nb], rfl, by decide⟩
  intro l hl
  change l ∈ [a,nb] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> decide

-- A genuine two-round proof: learn ¬a, restart, use the learned clause, and learn ⊥.
private theorem two_round_refutation : CDCLRefutation F := by
  refine ⟨line₂, [line₁], ?_, rfl⟩
  apply ProofRun.next (ProofRun.first first_natural first_learned) (by decide)
  · exact ⟨line₁.trail.entries, [], by simp, second_natural⟩
  · exact second_learned

-- A certificate cannot claim the learned clause at the earlier conflict position.
example : ¬ ({ line₁ with stop := 0 }).Justified F := by
  rintro ⟨_, D, hd, hstop⟩
  have he : D = [na,nb] := Option.some.inj hd.symm
  subst D
  exact (by decide : ¬ (backwardClauses line₁.trail.entries [na,nb])[0]? = some [na,na]) hstop

-- Each of the two trails contains two assignments and one conflict marker.
example : proofSize [line₂,line₁] = 6 := by decide

example : F.ResolutionDerivable [] := two_round_refutation.resolutionDerivable

example : ¬ CNFSat F := two_round_refutation.not_cnfSat

end CslibExtTest.Algorithms.SAT.CDCL.ProofSystem
