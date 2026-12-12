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
* The query `Q() :- R(x, y)` agrees with `neqQuery 0` on `{R(0, 1)}` but not on `{R(2, 2)}`.
* The constant-free query `Q() :- R(x, y)` and the query `Q() :- R(x, 7)` with a constant are
  both covered by `WithConstants.not_expresses_neqQuery`.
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

/-- `Q() :- R(x, y)`. -/
def qEdge : Query := ⟨[], [(0, [.var 0, .var 1])]⟩

/-- `qEdge` agrees with `neqQuery 0` on `D₁`... -/
example : [] ∈ WithConstants.answers D₁ qEdge := by
  refine ⟨fun v => v, ?_, rfl⟩
  unfold WithConstants.Satisfies
  decide

/-- ...but also holds on `D₂`, where `neqQuery 0` fails. -/
example : [] ∈ WithConstants.answers D₂ qEdge := by
  refine ⟨fun _ => 2, ?_, rfl⟩
  unfold WithConstants.Satisfies
  decide

example : ¬ ∀ D : DB, WithConstants.answers D qEdge = neqQuery 0 D :=
  not_expresses_neqQuery 0 qEdge

/-- `Q() :- R(x, 7)`, with the constant `7`. -/
def qConst : Query := ⟨[], [(0, [.var 0, .const 7])]⟩

example : ¬ ∀ D : DB, WithConstants.answers D qConst = neqQuery 0 D :=
  not_expresses_neqQuery 0 qConst

example : ¬ ∀ D : DB, WithConstants.answers D qConst = neqConstQuery 0 7 D :=
  not_expresses_neqConstQuery 0 7 qConst

/-- Inequality fails to be preserved even under the homomorphisms fixing no element. -/
example : ¬ PreservedUnderHom ∅ (neqQuery 0) :=
  not_preservedUnderHom_neqQuery 0 Set.finite_empty

/-- Inequality with the constant `5` fails to be preserved under the homomorphisms fixing `5`. -/
example : ¬ PreservedUnderHom {5} (neqConstQuery 1 5) :=
  not_preservedUnderHom_neqConstQuery 1 5 (Set.finite_singleton 5)

end Cslib.Databases.ConjunctiveQueryInequalityTests
