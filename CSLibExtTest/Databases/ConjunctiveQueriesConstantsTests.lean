/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueriesConstants

/-!
# Tests for conjunctive queries with constants

Queries over a binary relation `R` (relation `0`), with variables `x, y = 0, 1`:
* `withSeven = Q(x) :- R(x, 7)` is contained in `anyEdge = Q(x) :- R(x, y)`, through the
  homomorphism `y ↦ 7` that sends a variable to a constant, and through the frozen-body
  criterion at the bound `8`.
* `anyEdge` is not contained in `withSeven`: on the database with the single fact `R(0, 1)`,
  `anyEdge` has the answer `[0]` and `withSeven` has none. The failure is also read off
  `contained_iff_hom`: a homomorphism must fix the constant `7`.
* `withSeven` is not contained in `withEight = Q(x) :- R(x, 8)`: constants are fixed, so the
  two queries are incomparable although they are isomorphic as constant-free shapes.
* The embedding of constant-free queries carries the containment `Q(x) :- R(x, y), R(y, z)` in
  `Q(x) :- R(x, u)` over to the extension.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueriesConstantsTests

open Cslib.Databases.ConjunctiveQueries Cslib.Databases.ConjunctiveQueries.WithConstants

/-- `Q(x) :- R(x, 7)`. -/
def withSeven : Query := ⟨[.var 0], [(0, [.var 0, .const 7])]⟩

/-- `Q(x) :- R(x, 8)`. -/
def withEight : Query := ⟨[.var 0], [(0, [.var 0, .const 8])]⟩

/-- `Q(x) :- R(x, y)`. -/
def anyEdge : Query := ⟨[.var 0], [(0, [.var 0, .var 1])]⟩

/-- The homomorphism from `anyEdge` to `withSeven`: `x ↦ x` and `y ↦ 7`. -/
def toSeven : ℕ → Term := fun v => if v = 1 then .const 7 else .var v

/-- `toSeven` maps `anyEdge` to `withSeven`, sending the variable `y` to the constant `7`. -/
theorem hom_anyEdge_withSeven : Hom anyEdge withSeven toSeven := by
  unfold WithConstants.Hom anyEdge withSeven toSeven
  decide

/-- `Q(x) :- R(x, 7)` is contained in `Q(x) :- R(x, y)`. -/
theorem withSeven_contained_anyEdge : Contained withSeven anyEdge := by
  rw [WithConstants.contained_iff_hom]
  exact ⟨toSeven, hom_anyEdge_withSeven⟩

/-- Frozen-body membership at the bound `8`, by exhibiting the assignment: the frozen head
`[8]` of `withSeven` is an answer of `anyEdge` on the frozen body `R(8, 7)`. -/
theorem withSeven_contained_anyEdge_frozen :
    withSeven.head.map (Term.eval (freeze 8)) ∈ answers (canonDB 8 withSeven) anyEdge := by
  rw [WithConstants.mem_answers]
  refine ⟨fun v => if v = 1 then 7 else 8 + v, ?_, ?_⟩
  · unfold WithConstants.Satisfies WithConstants.canonDB anyEdge withSeven
    decide
  · decide

/-- The same containment through the frozen-body criterion at the bound `8`, from the frozen
membership above. -/
theorem withSeven_contained_anyEdge_of_frozen : Contained withSeven anyEdge := by
  have hN : ∀ c ∈ withSeven.consts ++ anyEdge.consts, c < 8 := by decide
  exact (WithConstants.contained_iff_mem_answers_canonDB withSeven anyEdge 8 hN).mpr
    withSeven_contained_anyEdge_frozen

/-- The database with the single fact `R(0, 1)`. -/
def oneFact : DB := fun r => if r = 0 then {[0, 1]} else ∅

/-- On `oneFact`, `Q(x) :- R(x, y)` has exactly the answer `[0]`. -/
theorem answers_anyEdge_oneFact : answers oneFact anyEdge = {[0]} := by
  ext t
  rw [WithConstants.mem_answers]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have h1 := hσ (0, [Term.var 0, Term.var 1]) (by simp [anyEdge])
    simp [oneFact, Term.eval] at h1
    have hhead : anyEdge.head.map (Term.eval σ) = [σ 0] := rfl
    rw [hhead]
    simp [h1.1]
  · intro ht
    simp only [Set.mem_singleton_iff] at ht
    subst ht
    refine ⟨fun v => v, ?_, rfl⟩
    intro a ha
    simp [anyEdge] at ha
    subst ha
    simp [oneFact, Term.eval]

/-- On `oneFact`, `Q(x) :- R(x, 7)` has no answer. -/
theorem answers_withSeven_oneFact : answers oneFact withSeven = ∅ := by
  ext t
  rw [WithConstants.mem_answers]
  constructor
  · rintro ⟨σ, hσ, -⟩
    have h1 := hσ (0, [Term.var 0, Term.const 7]) (by simp [withSeven])
    simp [oneFact, Term.eval] at h1
  · intro ht
    simp at ht

/-- On the empty database, the body-free query with head `[7, x]` answers exactly `[7, n]`
for `n : ℕ`: it exercises a head constant and a body-free head variable, showing the
all-of-`ℕ` assignment semantics. -/
theorem answers_headConst_emptyDB :
    answers (fun _ => ∅) (⟨[.const 7, .var 0], []⟩ : Query) = {t | ∃ n : ℕ, t = [7, n]} := by
  ext t
  simp only [WithConstants.mem_answers, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, -, rfl⟩
    exact ⟨σ 0, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨fun _ => n, ?_, rfl⟩
    intro a ha
    simp at ha

/-- `Q(x) :- R(x, y)` is not contained in `Q(x) :- R(x, 7)`, read off the answer sets on
`oneFact`. -/
theorem not_contained_anyEdge_withSeven : ¬ Contained anyEdge withSeven := by
  rw [WithConstants.contained_iff_answers_subset]
  intro hsub
  have h0 : [0] ∈ answers oneFact anyEdge := by simp [answers_anyEdge_oneFact]
  have h1 := hsub oneFact h0
  rw [answers_withSeven_oneFact] at h1
  simp at h1

/-- The same non-containment through the homomorphism theorem: a homomorphism from `withSeven`
to `anyEdge` would have to fix the constant `7`, but `anyEdge` has no atom with a constant. -/
theorem not_exists_hom_withSeven_anyEdge : ¬ ∃ h, Hom withSeven anyEdge h := by
  rintro ⟨h, -, hbody⟩
  have hb := hbody (0, [.var 0, .const 7]) (by simp [withSeven])
  simp [anyEdge, Term.subst] at hb

/-- Constants are fixed: `Q(x) :- R(x, 7)` is not contained in `Q(x) :- R(x, 8)`. -/
theorem not_contained_withSeven_withEight : ¬ Contained withSeven withEight := by
  rw [WithConstants.contained_iff_hom]
  rintro ⟨h, -, hbody⟩
  have hb := hbody (0, [.var 0, .const 8]) (by simp [withEight])
  simp [withSeven, Term.subst] at hb

/-- `Q(x) :- R(x, y), R(y, z)` as a constant-free query. -/
def path2 : CQ := ⟨[0], [(0, [0, 1]), (0, [1, 2])]⟩

/-- `Q(x) :- R(x, u)` as a constant-free query. -/
def edge : CQ := ⟨[0], [(0, [0, 5])]⟩

/-- The embedded constant-free queries keep their containment. -/
theorem ofCQ_path2_contained_edge : Contained (ofCQ path2) (ofCQ edge) := by
  rw [WithConstants.contained_ofCQ_iff, ConjunctiveQueries.contained_iff_hom]
  exact ⟨fun v => if v = 5 then 1 else v, by unfold ConjunctiveQueries.Hom path2 edge; decide⟩

/-- Constant-free answer inclusion for the path/edge pair, through the bridge
`contained_iff_answers_subset`: every answer of `path2` is an answer of `edge`. -/
theorem answers_path2_subset_edge (D : DB) :
    ConjunctiveQueries.answers D path2 ⊆ ConjunctiveQueries.answers D edge := by
  have hC : ConjunctiveQueries.Contained path2 edge := by
    rw [ConjunctiveQueries.contained_iff_hom]
    exact ⟨fun v => if v = 5 then 1 else v,
      by unfold ConjunctiveQueries.Hom path2 edge; decide⟩
  exact (ConjunctiveQueries.contained_iff_answers_subset path2 edge).mp hC D

end Cslib.Databases.ConjunctiveQueriesConstantsTests
