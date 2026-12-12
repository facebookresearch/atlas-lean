/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryHomPreservation

/-!
# Tests for the preservation of conjunctive queries under homomorphisms

Queries over a binary relation `R` (relation `0`) and a unary relation `S` (relation `1`):
* Constant-free: `Q(x) :- R(x, y)` has the answer `0` on `{R(0, 1)}`; collapsing every element
  to `2` maps this database into `{R(2, 2)}`, where `2` is an answer.
* With a constant: `Q(x) :- R(x, 5)` has the answer `1` on `{R(1, 5)}`; renaming `1` to `3` and
  fixing `5` maps this database into `{R(3, 5)}`, where `3` is an answer.
* Fixing the constants cannot be dropped: `Q() :- S(5)` holds on `{S(5)}`, and renaming `5` to
  `6` maps every fact of `{S(5)}` to the fact of `{S(6)}`, but `Q` fails on `{S(6)}`.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueryHomPreservationTests

open Cslib.Databases.ConjunctiveQueries
open Cslib.Databases.ConjunctiveQueries.WithConstants

/-! ### A constant-free query -/

/-- `Q(x) :- R(x, y)` with `x, y = 0, 1`. -/
def qEdge : CQ := ⟨[0], [(0, [0, 1])]⟩

/-- The database `{R(0, 1)}`. -/
def D₁ : DB := fun r => if r = 0 then {[0, 1]} else ∅

/-- The database `{R(2, 2)}`. -/
def D₂ : DB := fun r => if r = 0 then {[2, 2]} else ∅

/-- Collapsing every element to `2` is a database homomorphism from `D₁` to `D₂`. -/
theorem dbHom_const_two : DBHom ∅ D₁ D₂ (fun _ => 2) := by
  refine ⟨fun c hc => absurd hc (Set.notMem_empty c), fun r u hu => ?_⟩
  by_cases hr : r = 0 <;> simp_all [D₁, D₂]

example : [0] ∈ ConjunctiveQueries.answers D₁ qEdge :=
  ⟨id, by unfold ConjunctiveQueries.Satisfies; decide, rfl⟩

/-- The answer `0` of `qEdge` on `D₁` is carried to the answer `2` on `D₂`. -/
example : [2] ∈ ConjunctiveQueries.answers D₂ qEdge :=
  ConjunctiveQueries.map_mem_answers_of_hom (t := [0]) dbHom_const_two
    ⟨id, by unfold ConjunctiveQueries.Satisfies; decide, rfl⟩

/-! ### A query with a constant -/

/-- `Q(x) :- R(x, 5)`, with the variable `x = 0` and the constant `5`. -/
def qConst : Query := ⟨[.var 0], [(0, [.var 0, .const 5])]⟩

/-- The database `{R(1, 5)}`. -/
def D₃ : DB := fun r => if r = 0 then {[1, 5]} else ∅

/-- The database `{R(3, 5)}`. -/
def D₄ : DB := fun r => if r = 0 then {[3, 5]} else ∅

/-- Renaming `1` to `3`, the identity elsewhere. -/
def rename13 : ℕ → ℕ := fun v => if v = 1 then 3 else v

/-- `rename13` fixes the constant `5` of `qConst` and maps `D₃` into `D₄`. -/
theorem dbHom_rename13 : DBHom {c | c ∈ qConst.consts} D₃ D₄ rename13 := by
  refine ⟨fun c hc => ?_, fun r u hu => ?_⟩
  · simp only [qConst, Query.consts, Set.mem_ofPred_eq] at hc
    simp [Term.consts] at hc
    simp [hc, rename13]
  · by_cases hr : r = 0 <;> simp_all [D₃, D₄, rename13]

/-- `1` is an answer of `qConst` on `D₃`, via `x ↦ 1`. -/
theorem one_mem_answers_D₃ : [1] ∈ WithConstants.answers D₃ qConst :=
  ⟨fun _ => 1, by unfold WithConstants.Satisfies; decide, rfl⟩

/-- The answer `1` of `qConst` on `D₃` is carried to the answer `3` on `D₄`. -/
example : [3] ∈ WithConstants.answers D₄ qConst :=
  WithConstants.map_mem_answers_of_hom dbHom_rename13 one_mem_answers_D₃

/-! ### Fixing the constants is needed -/

/-- The Boolean query `Q() :- S(5)`. -/
def qS5 : Query := ⟨[], [(1, [.const 5])]⟩

/-- The database `{S(5)}`. -/
def D₅ : DB := fun r => if r = 1 then {[5]} else ∅

/-- The database `{S(6)}`. -/
def D₆ : DB := fun r => if r = 1 then {[6]} else ∅

/-- Renaming `5` to `6`, the identity elsewhere. -/
def rename56 : ℕ → ℕ := fun v => if v = 5 then 6 else v

/-- `rename56` maps every fact of `D₅` to a fact of `D₆` (fixing no constant). -/
theorem dbHom_rename56 : DBHom ∅ D₅ D₆ rename56 := by
  refine ⟨fun c hc => absurd hc (Set.notMem_empty c), fun r u hu => ?_⟩
  by_cases hr : r = 1 <;> simp_all [D₅, D₆, rename56]

example : [] ∈ WithConstants.answers D₅ qS5 :=
  ⟨id, by unfold WithConstants.Satisfies; decide, rfl⟩

/-- `qS5` has no answer on `D₆`, although `D₅` maps to `D₆` by `rename56`, which moves the
constant `5` of `qS5`. -/
theorem not_mem_answers_D₆ : [] ∉ WithConstants.answers D₆ qS5 := by
  rintro ⟨σ, hσ, -⟩
  have h := hσ (1, [.const 5]) (by simp [qS5])
  simp [D₆, Term.eval] at h

/-- The hypothesis that the homomorphism fixes the constants of the query cannot be dropped. -/
example : ¬ ∀ (D D' : DB) (f : ℕ → ℕ), DBHom ∅ D D' f →
    ∀ t ∈ WithConstants.answers D qS5, t.map f ∈ WithConstants.answers D' qS5 :=
  fun h => not_mem_answers_D₆
    (h D₅ D₆ rename56 dbHom_rename56 [] ⟨id, by unfold WithConstants.Satisfies; decide, rfl⟩)

end Cslib.Databases.ConjunctiveQueryHomPreservationTests
