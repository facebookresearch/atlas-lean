/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryChains

/-!
# Tests for the decreasing chain of path queries

Statement pins. `pathQuery 2` is `Q(x) :- R(x, y), R(y, z)`. The containment of `pathQuery 2` in
`pathQuery 1` is checked through an explicit homomorphism. Its strictness is checked directly on
the database with the single fact `R(0, 1)`, where `pathQuery 1` has an answer and `pathQuery 2`
none.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueryChainsTests

open Cslib.Databases.ConjunctiveQueries

/-- Pin: longer paths are contained in shorter ones. -/
theorem contained_pathQuery_succ_pin :
    ∀ n : ℕ, Contained (pathQuery (n + 1)) (pathQuery n) :=
  contained_pathQuery_succ

/-- Pin: shorter paths are not contained in longer ones. -/
theorem not_contained_pathQuery_succ_pin :
    ∀ n : ℕ, ¬ Contained (pathQuery n) (pathQuery (n + 1)) :=
  not_contained_pathQuery_succ

/-- The first members of the chain. -/
example : pathQuery 0 = ⟨[0], []⟩ ∧ pathQuery 2 = ⟨[0], [(0, [0, 1]), (0, [1, 2])]⟩ :=
  ⟨rfl, rfl⟩

/-- The identity is a homomorphism from `pathQuery 1` to `pathQuery 2`. -/
example : Hom (pathQuery 1) (pathQuery 2) id := by
  unfold Hom
  decide

/-- The database with the single fact `R(0, 1)`. -/
def D₁ : DB := fun r => if r = 0 then {[0, 1]} else ∅

/-- `pathQuery 1` has the answer `0` on `D₁`... -/
example : Satisfies D₁ (pathQuery 1) id := by
  unfold Satisfies
  decide

/-- ...but no assignment satisfies `pathQuery 2` on `D₁`. -/
theorem not_satisfies_pathQuery_two (τ : Assign) : ¬ Satisfies D₁ (pathQuery 2) τ := by
  intro hτ
  have h₁ := hτ (0, [0, 1]) (by decide)
  have h₂ := hτ (0, [1, 2]) (by decide)
  simp [D₁] at h₁ h₂
  omega

/-- The strictness at `n = 1`, read off `D₁` without the general theorem. -/
example : ¬ Contained (pathQuery 1) (pathQuery 2) := fun hC => by
  obtain ⟨τ, hτ, -⟩ := hC D₁ id (by unfold Satisfies; decide)
  exact not_satisfies_pathQuery_two τ hτ

/-- The whole chain. -/
example : ∀ n : ℕ, Contained (pathQuery (n + 1)) (pathQuery n) ∧
    ¬ Contained (pathQuery n) (pathQuery (n + 1)) :=
  fun n => ⟨contained_pathQuery_succ n, not_contained_pathQuery_succ n⟩

end Cslib.Databases.ConjunctiveQueryChainsTests
