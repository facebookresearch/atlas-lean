/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.ConjunctiveQueryHomomorphisms
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Conjunctive queries cannot express inequality

No admissible conjunctive query with constants has, on every database, the answers of either
Boolean query below; both are expressed with an inequality, and neither is preserved under
database homomorphisms. This file applies `WithConstants.mem_answers_of_databaseHom` of
`CSLibExt.ComputerScience.ConjunctiveQueryHomomorphisms` and does not change it.

* `neqQuery r`: the Boolean query `∃ x ∃ y (R(x, y) ∧ x ≠ y)` over the relation `R = r`.
  `WithConstants.exists_databaseHom_neqQuery`: for every finite set `C`, some database
  homomorphism fixing `C` goes from a database where it holds to one where it fails.
  `WithConstants.not_expresses_neqQuery`: no admissible conjunctive query with constants has
  its answers on every database.
* `neqConstQuery s a`: the Boolean query `∃ x (S(x) ∧ x ≠ a)` over the relation `S = s`, for a
  constant `a`. `WithConstants.exists_databaseHom_neqConstQuery`,
  `WithConstants.not_expresses_neqConstQuery`: the same two facts.

A Boolean query is given as a map from databases to sets of tuples whose only possible member is
the empty tuple `[]` (true); this encoding is our own. Assignments range over all of `ℕ`.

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
private theorem exists_fresh_pair (C : Finset ℕ) : ∃ n : ℕ, n ∉ C ∧ n + 1 ∉ C := by
  refine ⟨C.sup id + 1, fun h => ?_, fun h => ?_⟩
  · have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  · have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega

namespace WithConstants

/-- **Inequality is not preserved under homomorphisms.** For every relation `r` and every finite
set `C` of domain elements, there are databases `D` and `D'` with a database homomorphism
`DatabaseHom C D D' [] []` (between the empty tuples, fixing the elements of `C` in the active
domain of `D`) such that `neqQuery r` (`∃ x ∃ y (R(x, y) ∧ x ≠ y)`) holds on `D` and fails on
`D'`. Compare Arenas, Barceló, Libkin, Martens and Pieris, *Principles of Databases*, p. 105,
where the example `{R(a, b)}`, `{R(c, c)}` is given with no constant fixed; the case of an
arbitrary finite `C` is derived here. -/
theorem exists_databaseHom_neqQuery (r : ℕ) (C : Finset ℕ) :
    ∃ D D' : DB, DatabaseHom C D D' [] [] ∧ [] ∈ neqQuery r D ∧ [] ∉ neqQuery r D' := by
  obtain ⟨n, -, hn1⟩ := exists_fresh_pair C
  refine ⟨fun r' => if r' = r then {[n, n + 1]} else ∅,
    fun r' => if r' = r then {[n, n]} else ∅, ⟨rfl, by simp, by simp, fun _ => n, ?_, ?_, ?_, rfl⟩,
    ⟨rfl, n, n + 1, by simp, by omega⟩, ?_⟩
  · intro _ _
    exact ⟨r, [n, n], by simp, by simp⟩
  · rintro c hc ⟨r', row, hrow, hx⟩
    by_cases hr : r' = r
    · simp only [hr, ↓reduceIte, Finset.mem_singleton] at hrow
      subst hrow
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact absurd hc hn1
    · simp [hr] at hrow
  · intro r' row hrow
    by_cases hr : r' = r
    · simp only [hr, ↓reduceIte, Finset.mem_singleton] at hrow ⊢
      subst hrow
      rfl
    · simp [hr] at hrow
  · rintro ⟨-, a, b, hab, hne⟩
    simp only [↓reduceIte, Finset.mem_singleton, List.cons.injEq] at hab
    exact hne (hab.1.trans hab.2.1.symm)

/-- **Inequality with a constant is not preserved under homomorphisms.** For every relation `s`,
constant `a` and finite set `C` of domain elements, even with `a ∈ C`, there are databases `D`
and `D'` with a database homomorphism `DatabaseHom C D D' [] []` (between the empty tuples,
fixing the elements of `C` in the active domain of `D`) such that `neqConstQuery s a`
(`∃ x (S(x) ∧ x ≠ a)`) holds on `D` and fails on `D'`. Compare Arenas, Barceló, Libkin, Martens
and Pieris, *Principles of Databases*, p. 105, where the example `{S(b)}`, `{S(a)}` is given
with the constant `a` fixed; the case of an arbitrary finite `C` is derived here. -/
theorem exists_databaseHom_neqConstQuery (s a : ℕ) (C : Finset ℕ) :
    ∃ D D' : DB, DatabaseHom C D D' [] [] ∧ [] ∈ neqConstQuery s a D ∧
      [] ∉ neqConstQuery s a D' := by
  obtain ⟨b, hb, -⟩ := exists_fresh_pair (insert a C)
  have hba : b ≠ a := fun h => hb (h ▸ Finset.mem_insert_self a C)
  have hbC : b ∉ C := fun h => hb (Finset.mem_insert_of_mem h)
  refine ⟨fun r' => if r' = s then {[b]} else ∅,
    fun r' => if r' = s then {[a]} else ∅, ⟨rfl, by simp, by simp, fun _ => a, ?_, ?_, ?_, rfl⟩,
    ⟨rfl, b, by simp, hba⟩, ?_⟩
  · intro _ _
    exact ⟨s, [a], by simp, by simp⟩
  · rintro c hc ⟨r', row, hrow, hx⟩
    by_cases hr : r' = s
    · simp only [hr, ↓reduceIte, Finset.mem_singleton] at hrow
      subst hrow
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact absurd hc hbC
    · simp [hr] at hrow
  · intro r' row hrow
    by_cases hr : r' = s
    · simp only [hr, ↓reduceIte, Finset.mem_singleton] at hrow ⊢
      subst hrow
      rfl
    · simp [hr] at hrow
  · rintro ⟨-, c, hc, hne⟩
    simp only [↓reduceIte, Finset.mem_singleton, List.cons.injEq] at hc
    exact hne hc.1

/-- A Boolean answer forces an empty head: `[] ∈ answers D Q` implies `Q.head = []`. -/
private theorem head_eq_nil_of_nil_mem_answers {D : DB} {Q : Query} (h : [] ∈ answers D Q) :
    Q.head = [] := by
  obtain ⟨σ, -, hhead⟩ := h
  exact List.map_eq_nil_iff.mp hhead

/-- **Conjunctive queries cannot express inequality.** For every relation `r`, no conjunctive
query with constants `Q` that is admissible over a schema `S` (`hQ`: a nonempty body, a
variable-only head whose terms occur in body atoms, schema-correct relation names and arities)
has `answers D Q = neqQuery r D` (the Boolean query `∃ x ∃ y (R(x, y) ∧ x ≠ y)`) on every
database `D`. Assignments range over all of `ℕ`. Compare Arenas, Barceló, Libkin, Martens and
Pieris, *Principles of Databases*, p. 105; the formulation with `Query.Admissible` and
assignments over all of `ℕ` is derived here. -/
theorem not_expresses_neqQuery (r : ℕ) (S : Schema) (Q : Query) (hQ : Q.Admissible S) :
    ¬ ∀ D : DB, answers D Q = neqQuery r D := by
  intro hQD
  obtain ⟨D, D', hhom, hD, hD'⟩ := exists_databaseHom_neqQuery r Q.consts.toFinset
  rw [← hQD] at hD hD'
  have hlen : ([] : List ℕ).length = Q.head.length := by
    simp [head_eq_nil_of_nil_mem_answers hD]
  exact hD' (mem_answers_of_databaseHom S Q hQ D D' [] [] hlen hhom hD)

/-- **Conjunctive queries cannot express inequality with a constant.** For every relation `s`
and constant `a`, no conjunctive query with constants `Q` that is admissible over a schema `S`
(`hQ`: a nonempty body, a variable-only head whose terms occur in body atoms, schema-correct
relation names and arities) has `answers D Q = neqConstQuery s a D` (the Boolean query
`∃ x (S(x) ∧ x ≠ a)`) on every database `D`. Assignments range over all of `ℕ`. Compare
Arenas, Barceló, Libkin, Martens and Pieris, *Principles of Databases*, p. 105; the
formulation with `Query.Admissible` and assignments over all of `ℕ` is derived here. -/
theorem not_expresses_neqConstQuery (s a : ℕ) (S : Schema) (Q : Query) (hQ : Q.Admissible S) :
    ¬ ∀ D : DB, answers D Q = neqConstQuery s a D := by
  intro hQD
  obtain ⟨D, D', hhom, hD, hD'⟩ := exists_databaseHom_neqConstQuery s a Q.consts.toFinset
  rw [← hQD] at hD hD'
  have hlen : ([] : List ℕ).length = Q.head.length := by
    simp [head_eq_nil_of_nil_mem_answers hD]
  exact hD' (mem_answers_of_databaseHom S Q hQ D D' [] [] hlen hhom hD)

end WithConstants

end Cslib.Databases.ConjunctiveQueries
