/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryFiniteDomain

/-!
# Tests for containment of conjunctive queries over a finite domain

Statement pins. With `n = 2`: `cliqueQuery 2` (a loop-free triangle) is contained in `loopQuery`
over two values but not over all of `ℕ`, so containment over a finite domain does not give a
homomorphism. Over three values the containment fails: the triangle on `0, 1, 2` has no loop.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueryFiniteDomainTests

open Cslib.Databases.ConjunctiveQueries

/-- Pin: a homomorphism gives containment over every finite domain. -/
theorem containedFin_of_hom_pin : ∀ {n : ℕ} {Q Q' : CQ} {h : ℕ → ℕ}, Hom Q' Q h →
    ContainedFin n Q Q' :=
  containedFin_of_hom

/-- Pin: the clique is contained in the loop over `n` values. -/
theorem containedFin_clique_loop_pin : ∀ n : ℕ, ContainedFin n (cliqueQuery n) loopQuery :=
  containedFin_clique_loop

/-- Pin: no homomorphism from the loop to the clique. -/
theorem not_hom_loop_clique_pin : ∀ n : ℕ, ¬ ∃ h, Hom loopQuery (cliqueQuery n) h :=
  not_hom_loop_clique

/-- Over two values, the triangle query is contained in the loop query. -/
example : ContainedFin 2 (cliqueQuery 2) loopQuery := containedFin_clique_loop 2

/-- Over all of `ℕ`, it is not: there is no homomorphism. -/
example : ¬ Contained (cliqueQuery 2) loopQuery := fun h =>
  not_hom_loop_clique 2 ((contained_iff_hom _ _).mp h)

/-- The database whose relation `R` is the loop-free triangle on `0, 1, 2`. -/
def triangle : DB := fun r =>
  if r = 0 then {[0, 1], [1, 0], [0, 2], [2, 0], [1, 2], [2, 1]} else ∅

/-- An assignment with values below `3` that is one-to-one on `0, 1, 2`. -/
def onto3 : Assign := fun v => if v < 3 then v else 0

/-- Over three values the containment fails: the triangle satisfies `cliqueQuery 2` but has no
loop. -/
example : ¬ ContainedFin 3 (cliqueQuery 2) loopQuery := by
  intro h
  have hσn : ∀ v, onto3 v < 3 := by
    intro v
    unfold onto3
    split <;> omega
  have hsat : Satisfies triangle (cliqueQuery 2) onto3 := by
    unfold Satisfies
    decide
  obtain ⟨τ, -, hτ, -⟩ := h triangle onto3 hσn hsat
  have hloop := hτ (0, [0, 0]) (by simp [loopQuery])
  have key : ∀ l ∈ triangle 0, l[0]? ≠ l[1]? := by decide
  exact key _ hloop rfl

end Cslib.Databases.ConjunctiveQueryFiniteDomainTests
