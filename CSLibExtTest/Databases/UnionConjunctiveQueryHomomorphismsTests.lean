/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.UnionConjunctiveQueryHomomorphisms

/-!
# Tests for preservation of unions of conjunctive queries under homomorphisms

The identity map is a homomorphism from a database to any database containing it, so answers of a
union are kept when facts are added; and the theorem applies to a union whose constants are listed.
-/

open Cslib.Databases.ConjunctiveQueries (DB)
open Cslib.Databases.ConjunctiveQueries.WithConstants

namespace CSLibExtTest.Databases.UnionConjunctiveQueryHomomorphismsTests

example (U : List Query) (D D' : DB) (a : List ℕ)
    (hhom : DatabaseHom (U.flatMap Query.consts).toFinset D D' a a) (ha : a ∈ uanswers D U) :
    a ∈ uanswers D' U :=
  mem_uanswers_of_databaseHom U _
    (fun q hq _ hc => List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨q, hq, hc⟩)) D D' a a hhom ha

end CSLibExtTest.Databases.UnionConjunctiveQueryHomomorphismsTests
