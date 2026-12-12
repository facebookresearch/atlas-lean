/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.ConjunctiveQueryCores
public import CSLibExt.Databases.SafeConjunctiveQueries
public import CSLibExt.ComputerScience.ConjunctiveQueryAnswers
public import Mathlib.Data.Set.Function

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

def DatabaseHom (C : Finset ℕ) (D D' : DB) (a b : List ℕ) : Prop :=
  a.length = b.length ∧
    (∀ x ∈ a, x ∈ databaseActiveDomain D) ∧
    (∀ x ∈ b, x ∈ databaseActiveDomain D') ∧
    ∃ h : ℕ → ℕ,
      Set.MapsTo h (databaseActiveDomain D) (databaseActiveDomain D') ∧
      (∀ c ∈ C, c ∈ databaseActiveDomain D → h c = c) ∧
      (∀ (r : ℕ) (row : List ℕ), row ∈ D r → row.map h ∈ D' r) ∧
      a.map h = b

/-- **Conjunctive queries are preserved under homomorphisms.** Let `Q` be an admissible
conjunctive query of arity `Q.head.length`, and let `C = Q.consts.toFinset`. For databases
`D`, `D'` and tuples `a`, `b` of that arity in their respective whole-database active domains,
if a database homomorphism fixing `C` maps `a` to `b` and `a ∈ answers D Q`, then
`b ∈ answers D' Q`.

`hQ` requires a nonempty body, a variable-only head whose terms occur in body atoms, and
schema-correct relation names and arities, as in Definition 12.1 of the source. Constants and
variables are disjoint terms indexed by natural numbers; repeated head variables keep their
positions. `DatabaseHom` represents the active-domain map by a total map on `ℕ`, constrained
only on the source active domain. It fixes only the constants in that domain and preserves
all database facts. The whole active domain need not be finite, and the map need not be
injective or surjective. Boolean queries are included by taking both tuples to be empty.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, the definition before Example 13.4 (p. 103),
Definition 13.5 and Proposition 13.6 (p. 104), <https://github.com/pdm-book/community>. -/
theorem_wanted mem_answers_of_databaseHom
    (S : Schema) (Q : Query) (hQ : Q.Admissible S) (D D' : DB) (a b : List ℕ)
    (ha_length : a.length = Q.head.length)
    (hhom : DatabaseHom Q.consts.toFinset D D' a b) (ha : a ∈ answers D Q) :
    b ∈ answers D' Q

end Cslib.Databases.ConjunctiveQueries.WithConstants
