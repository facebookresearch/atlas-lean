/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.Datalog.Homomorphisms

/-!
# Tests for monotonicity and homomorphism preservation of Datalog queries

Adding facts keeps every answer, and for a constant-free program any map of the domain that sends
facts to facts sends answers to answers.
-/

open Cslib.Databases.Datalog Cslib.Databases.ConjunctiveQueries.WithConstants

namespace CSLibExtTest.Databases.Datalog.HomomorphismsTests

example (P : Program) (R : ℕ) (D : Set Fact) (f : Fact) (t : List ℕ)
    (ht : t ∈ P.answers R D) : t ∈ P.answers R (insert f D) :=
  P.answers_mono R (Set.subset_insert f D) ht

example (P : Program) (hP : P.consts = ∅) (R : ℕ) (D D' : Set Fact) (h : ℕ → ℕ)
    (hD : ∀ f ∈ D, (f.1, f.2.map h) ∈ D') (t : List ℕ) (ht : t ∈ P.answers R D) :
    t.map h ∈ P.answers R D' :=
  Program.answers_preserved_under_hom.1 P R D D' h (by simp [hP]) hD t ht

end CSLibExtTest.Databases.Datalog.HomomorphismsTests
