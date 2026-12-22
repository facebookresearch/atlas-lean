/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryInequality

/-!
# Tests for the inexpressibility of inequality by conjunctive queries

Over a binary relation `R` (relation `0`) and a unary relation `S` (relation `1`):
* `neqQuery 0` holds on `{R(0, 1)}` and fails on `{R(2, 2)}`; `neqConstQuery 1 5` holds on
  `{S(4)}` and fails on `{S(5)}`.
* The admissible query `Q() :- R(x, y)` holds on both `{R(0, 1)}` and `{R(2, 2)}`, so it does
  not express `neqQuery 0`; both inexpressibility theorems apply to it and to the admissible
  query `Q() :- R(x, 7)` with a constant.
* The non-preservation witnesses at `C = ∅` and `C = {5}`.
* Fixing the constants cannot be dropped from `mem_answers_of_databaseHom`: `Q() :- S(5)` holds
  on `{S(5)}`, and a database homomorphism fixing no element maps `{S(5)}` to `{S(6)}`, where
  `Q` fails.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueryInequalityTests

open Cslib.Databases.ConjunctiveQueries
open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The database `{R(0, 1)}`. -/
def D₁ : DB := fun r => if r = 0 then {[0, 1]} else ∅

/-- The database `{R(2, 2)}`. -/
def D₂ : DB := fun r => if r = 0 then {[2, 2]} else ∅

example : [] ∈ neqQuery 0 D₁ := ⟨rfl, 0, 1, by simp [D₁], by decide⟩

example : [] ∉ neqQuery 0 D₂ := by
  rintro ⟨-, a, b, hab, hne⟩
  simp [D₂] at hab
  omega

/-- The database `{S(4)}`. -/
def D₃ : DB := fun r => if r = 1 then {[4]} else ∅

/-- The database `{S(5)}`. -/
def D₄ : DB := fun r => if r = 1 then {[5]} else ∅

example : [] ∈ neqConstQuery 1 5 D₃ := ⟨rfl, 4, by simp [D₃], by decide⟩

example : [] ∉ neqConstQuery 1 5 D₄ := by
  rintro ⟨-, b, hb, hne⟩
  simp [D₄] at hb
  exact hne hb

/-- The schema with the binary relation `0` and the unary relation `1`. -/
def schema : Schema := ⟨{0, 1}, fun r => if r = 0 then 2 else 1⟩

/-- `Q() :- R(x, y)`. -/
def qEdge : Query := ⟨[], [(0, [.var 0, .var 1])]⟩

theorem qEdge_admissible : qEdge.Admissible schema := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> simp [qEdge, schema]

/-- `qEdge` holds on `D₁`, where `neqQuery 0` holds... -/
example : [] ∈ answers D₁ qEdge := by
  refine ⟨fun v => v, ?_, rfl⟩
  unfold WithConstants.Satisfies
  decide

/-- ...and also on `D₂`, where `neqQuery 0` fails. -/
example : [] ∈ answers D₂ qEdge := by
  refine ⟨fun _ => 2, ?_, rfl⟩
  unfold WithConstants.Satisfies
  decide

example : ¬ ∀ D : DB, answers D qEdge = neqQuery 0 D :=
  not_expresses_neqQuery 0 schema qEdge qEdge_admissible

/-- `Q() :- R(x, 7)`, with the constant `7`. -/
def qConst : Query := ⟨[], [(0, [.var 0, .const 7])]⟩

theorem qConst_admissible : qConst.Admissible schema := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> simp [qConst, schema]

example : ¬ ∀ D : DB, answers D qConst = neqQuery 0 D :=
  not_expresses_neqQuery 0 schema qConst qConst_admissible

example : ¬ ∀ D : DB, answers D qConst = neqConstQuery 0 7 D :=
  not_expresses_neqConstQuery 0 7 schema qConst qConst_admissible

/-- Inequality fails to be preserved even under the homomorphisms fixing no element. -/
example : ∃ D D' : DB, DatabaseHom ∅ D D' [] [] ∧ [] ∈ neqQuery 0 D ∧ [] ∉ neqQuery 0 D' :=
  exists_databaseHom_neqQuery 0 ∅

/-- Inequality with the constant `5` fails to be preserved under the homomorphisms fixing `5`. -/
example : ∃ D D' : DB, DatabaseHom {5} D D' [] [] ∧ [] ∈ neqConstQuery 1 5 D ∧
    [] ∉ neqConstQuery 1 5 D' :=
  exists_databaseHom_neqConstQuery 1 5 {5}

/-! ### Fixing the constants is needed -/

/-- The Boolean query `Q() :- S(5)`. -/
def qS5 : Query := ⟨[], [(1, [.const 5])]⟩

theorem qS5_admissible : qS5.Admissible schema := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> simp [qS5, schema]

/-- The database `{S(6)}`. -/
def D₆ : DB := fun r => if r = 1 then {[6]} else ∅

/-- Sending every element to `6` is a database homomorphism from `D₄ = {S(5)}` to `D₆` that
fixes no element. -/
theorem databaseHom_D₄_D₆ : DatabaseHom ∅ D₄ D₆ [] [] := by
  refine ⟨rfl, by simp, by simp, fun _ => 6, fun _ _ => ⟨1, [6], by simp [D₆], by simp⟩,
    by simp, fun r row hrow => ?_, rfl⟩
  by_cases hr : r = 1
  · simp only [D₄, D₆, hr, ↓reduceIte, Finset.mem_singleton] at hrow ⊢
    subst hrow
    rfl
  · simp [D₄, hr] at hrow

theorem nil_mem_answers_D₄ : [] ∈ answers D₄ qS5 :=
  ⟨id, by unfold WithConstants.Satisfies; decide, rfl⟩

/-- `qS5` has no answer on `D₆`, although `D₄` maps to `D₆`, by a map moving the constant `5`
of `qS5`. -/
theorem nil_not_mem_answers_D₆ : [] ∉ answers D₆ qS5 := by
  rintro ⟨σ, hσ, -⟩
  have h := hσ (1, [.const 5]) (by simp [qS5])
  simp [D₆, Term.eval] at h

/-- The constants of the query must be fixed in `mem_answers_of_databaseHom`. -/
example : ¬ ∀ (D D' : DB), DatabaseHom ∅ D D' [] [] →
    [] ∈ answers D qS5 → [] ∈ answers D' qS5 :=
  fun h => nil_not_mem_answers_D₆ (h D₄ D₆ databaseHom_D₄_D₆ nil_mem_answers_D₄)

end Cslib.Databases.ConjunctiveQueryInequalityTests
