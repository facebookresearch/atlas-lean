/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryHomPreservation
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Conjunctive queries cannot express inequality

No conjunctive query with constants has, on every database, the answers of either Boolean
query below; both are expressed with an inequality, and neither is preserved under database
homomorphisms. This file applies the preservation theorem of
`CSLibExt.Databases.ConjunctiveQueryHomPreservation` and does not change it.

* `neqQuery r`: the Boolean query `∃ x ∃ y (R(x, y) ∧ x ≠ y)` over the relation `R = r`.
  `not_preservedUnderHom_neqQuery`: it is not preserved under the database homomorphisms fixing
  any finite set of domain elements. `WithConstants.not_expresses_neqQuery`: no conjunctive
  query with constants has its answers on every database.
* `neqConstQuery s a`: the Boolean query `∃ x (S(x) ∧ x ≠ a)` over the relation `S = s`, for a
  constant `a`. `not_preservedUnderHom_neqConstQuery`,
  `WithConstants.not_expresses_neqConstQuery`: the same two facts.

A Boolean query is given as a map from databases to sets of tuples whose only possible member is
the empty tuple `[]` (true); this encoding is our own. Assignments range over all of `ℕ`, not
over the active domain, and no safety condition is imposed on queries.

## References

* M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Principles of Databases*,
  preliminary version, July 8, 2022, Chapter 13, "Expressiveness of CQs" (pp. 104–105).
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries

/-- The Boolean query `∃ x ∃ y (R(x, y) ∧ x ≠ y)` over the relation `R = r`: on a database `D`,
the set `{[]}` when `D r` contains a tuple `[a, b]` with `a ≠ b`, and `∅` otherwise. -/
def neqQuery (r : ℕ) (D : DB) : Set (List ℕ) :=
  {t | t = [] ∧ ∃ a b : ℕ, [a, b] ∈ D r ∧ a ≠ b}

/-- The Boolean query `∃ x (S(x) ∧ x ≠ a)` over the relation `S = s`, for a constant `a`: on a
database `D`, the set `{[]}` when `D s` contains a tuple `[b]` with `b ≠ a`, and `∅` otherwise. -/
def neqConstQuery (s a : ℕ) (D : DB) : Set (List ℕ) :=
  {t | t = [] ∧ ∃ b : ℕ, [b] ∈ D s ∧ b ≠ a}

/-- A finite set of natural numbers misses two consecutive numbers. -/
private theorem exists_fresh_pair {C : Set ℕ} (hC : C.Finite) :
    ∃ n : ℕ, n ∉ C ∧ n + 1 ∉ C := by
  obtain ⟨N, hN⟩ := hC.bddAbove
  exact ⟨N + 1, fun h => by have := hN h; omega, fun h => by have := hN h; omega⟩

/-- **Inequality is not preserved under homomorphisms.** For every relation `r` and every finite
set `C` of domain elements, the query `neqQuery r` (`∃ x ∃ y (R(x, y) ∧ x ≠ y)`) is not
preserved under the database homomorphisms fixing `C`. Compare
Arenas, Barceló, Libkin, Martens and Pieris, *Principles of Databases*, p. 105, where the
example `{R(a, b)}`, `{R(c, c)}` is given with no constant fixed; the case of an arbitrary
finite `C` is derived here. -/
theorem not_preservedUnderHom_neqQuery (r : ℕ) {C : Set ℕ} (hC : C.Finite) :
    ¬ PreservedUnderHom C (neqQuery r) := by
  obtain ⟨n, hn, hn1⟩ := exists_fresh_pair hC
  intro hP
  let D : DB := fun r' => if r' = r then {[n, n + 1]} else ∅
  let D' : DB := fun r' => if r' = r then {[n, n]} else ∅
  let f : ℕ → ℕ := fun v => if v = n + 1 then n else v
  have hf : DBHom C D D' f := by
    refine ⟨fun c hc => ?_, fun r' u hu => ?_⟩
    · have : c ≠ n + 1 := fun h => hn1 (h ▸ hc)
      simp [f, this]
    · by_cases hr : r' = r <;> simp_all [D, D', f]
  obtain ⟨-, a, b, hab, hne⟩ := hP D D' f hf [] ⟨rfl, n, n + 1, by simp [D], by omega⟩
  simp only [D', ↓reduceIte, Finset.mem_singleton, List.cons.injEq] at hab
  exact hne (hab.1.trans hab.2.1.symm)

/-- **Inequality with a constant is not preserved under homomorphisms.** For every relation `s`,
constant `a` and finite set `C` of domain elements, the query `neqConstQuery s a`
(`∃ x (S(x) ∧ x ≠ a)`) is not preserved under the database homomorphisms fixing `C`, even when
`a ∈ C`. Compare Arenas, Barceló, Libkin, Martens and Pieris, *Principles of
Databases*, p. 105, where the example `{S(b)}`, `{S(a)}` is given with `C = {a}`; the case of
an arbitrary finite `C` is derived here. -/
theorem not_preservedUnderHom_neqConstQuery (s a : ℕ) {C : Set ℕ} (hC : C.Finite) :
    ¬ PreservedUnderHom C (neqConstQuery s a) := by
  obtain ⟨b, hb, hb1⟩ := exists_fresh_pair (hC.insert a)
  have hba : b ≠ a := fun h => hb (h ▸ Set.mem_insert a C)
  have hbC : b ∉ C := fun h => hb (Set.mem_insert_of_mem a h)
  intro hP
  let D : DB := fun r' => if r' = s then {[b]} else ∅
  let D' : DB := fun r' => if r' = s then {[a]} else ∅
  let f : ℕ → ℕ := fun v => if v = b then a else v
  have hf : DBHom C D D' f := by
    refine ⟨fun c hc => ?_, fun r' u hu => ?_⟩
    · have : c ≠ b := fun h => hbC (h ▸ hc)
      simp [f, this]
    · by_cases hr : r' = s <;> simp_all [D, D', f]
  obtain ⟨-, c, hc, hne⟩ := hP D D' f hf [] ⟨rfl, b, by simp [D], hba⟩
  simp only [D', ↓reduceIte, Finset.mem_singleton, List.cons.injEq] at hc
  exact hne hc.1

namespace WithConstants

/-- **Conjunctive queries cannot express inequality.** For every relation `r`, no conjunctive
query with constants `Q` has `answers D Q = neqQuery r D` (the Boolean query
`∃ x ∃ y (R(x, y) ∧ x ≠ y)`) on every database `D`. Assignments range over all of `ℕ`; no safety
condition is assumed. Compare Arenas, Barceló, Libkin, Martens and Pieris, *Principles of
Databases*, p. 105; the formulation with assignments over all of `ℕ` and no safety condition is
derived here. -/
theorem not_expresses_neqQuery (r : ℕ) (Q : Query) :
    ¬ ∀ D : DB, answers D Q = neqQuery r D := by
  intro hQ
  have hfun : (fun D => answers D Q) = neqQuery r := funext hQ
  have hP := preservedUnderHom Q
  rw [hfun] at hP
  exact not_preservedUnderHom_neqQuery r Q.consts.finite_toSet hP

/-- **Conjunctive queries cannot express inequality with a constant.** For every relation `s`
and constant `a`, no conjunctive query with constants `Q` has
`answers D Q = neqConstQuery s a D` (the Boolean query `∃ x (S(x) ∧ x ≠ a)`) on every database
`D`. Assignments range over all of `ℕ`; no safety condition is assumed. Compare Arenas,
Barceló, Libkin, Martens and Pieris, *Principles of Databases*, p. 105; the formulation with
assignments over all of `ℕ` and no safety condition is derived here. -/
theorem not_expresses_neqConstQuery (s a : ℕ) (Q : Query) :
    ¬ ∀ D : DB, answers D Q = neqConstQuery s a D := by
  intro hQ
  have hfun : (fun D => answers D Q) = neqConstQuery s a := funext hQ
  have hP := preservedUnderHom Q
  rw [hfun] at hP
  exact not_preservedUnderHom_neqConstQuery s a Q.consts.finite_toSet hP

end WithConstants

end Cslib.Databases.ConjunctiveQueries
