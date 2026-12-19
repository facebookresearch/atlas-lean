/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.Datalog.CQContainment

/-!
# Tests for containment of a conjunctive query in a Datalog query

For the empty program the test reads: `Q` is contained in `(∅, T)` exactly when the frozen head
is a `T`-fact of the minimum model of the canonical database; and a containment gives the frozen
head as an answer on the canonical database.
-/

open Cslib.Databases.ConjunctiveQueries (DB)
open Cslib.Databases.ConjunctiveQueries.WithConstants Cslib.Databases.Datalog

namespace CSLibExtTest.Databases.Datalog.CQContainmentTests

example (Q : Query) (T N : ℕ) (hQ : ∀ c ∈ Q.consts, c < N) :
    (∀ D : DB, ∀ t ∈ answers D Q, (T, t) ∈ Program.minModel [] (ofDB D)) ↔
      (T, Q.head.map (Term.eval (freeze N))) ∈ Program.minModel [] (ofDB (canonDB N Q)) :=
  contained_iff_mem_minModel_canonDB Q [] T N hQ (by simp)

example (Q : Query) (P : Program) (T N : ℕ) (hQ : ∀ c ∈ Q.consts, c < N)
    (hP : ∀ R ∈ P, ∀ c ∈ R.query.consts, c < N)
    (hC : ∀ D : DB, ∀ t ∈ answers D Q, (T, t) ∈ P.minModel (ofDB D)) :
    (T, Q.head.map (Term.eval (freeze N))) ∈ P.minModel (ofDB (canonDB N Q)) :=
  (contained_iff_mem_minModel_canonDB Q P T N hQ hP).1 hC

end CSLibExtTest.Databases.Datalog.CQContainmentTests
