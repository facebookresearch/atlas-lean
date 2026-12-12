/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.QueryDeterminacy

/-!
# Tests for determinacy of a query by views

* A view set containing the query determines it, finitely and without restriction.
* Unrestricted determinacy implies finite determinacy: a database is a structure, and its
  answers there are its answers as a database.
* The empty structure satisfies a query with an empty body under every assignment.
-/

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

example (S : Schema) (Qs : Finset {Q : Query // Q.Admissible S})
    (Q0 : {Q : Query // Q.Admissible S}) (h : Q0 ∈ Qs) : FinitelyDetermines S Qs Q0 :=
  fun _ _ hQ => hQ Q0 h

example (S : Schema) (Qs : Finset {Q : Query // Q.Admissible S})
    (Q0 : {Q : Query // Q.Admissible S}) (h : Q0 ∈ Qs) : Determines S Qs Q0 :=
  fun _ _ hQ => hQ Q0 h

example (D : DB) (Q : Query) :
    structAnswers (fun r => (D r : Set (List ℕ))) Q = answers D Q := rfl

example (S : Schema) (Qs : Finset {Q : Query // Q.Admissible S})
    (Q0 : {Q : Query // Q.Admissible S}) (h : Determines S Qs Q0) :
    FinitelyDetermines S Qs Q0 :=
  fun D1 D2 hQ => h (fun r => (D1 r : Set (List ℕ))) (fun r => (D2 r : Set (List ℕ))) hQ

example (σ : Assign) : StructSatisfies (fun _ => ∅) ⟨[], []⟩ σ := by
  simp [StructSatisfies]

end Cslib.Databases.ConjunctiveQueries.WithConstants
