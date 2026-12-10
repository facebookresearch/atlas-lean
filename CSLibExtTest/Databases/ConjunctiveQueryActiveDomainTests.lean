/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Databases.ConjunctiveQueryActiveDomain

/-! # The active domain of a whole database -/

namespace CSLibExtTest.Databases.ConjunctiveQueryActiveDomainTests

open Cslib.Databases.ConjunctiveQueries Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The empty database has an empty active domain. -/
example : databaseActiveDomain (fun _ => ∅) = ∅ := by
  ext x
  simp [databaseActiveDomain]

/-- A value in a stored row belongs to the active domain. -/
example (D : DB) (r : ℕ) (row : List ℕ) (h : row ∈ D r) (x : ℕ) (hx : x ∈ row) :
    x ∈ databaseActiveDomain D :=
  ⟨r, row, h, hx⟩

end CSLibExtTest.Databases.ConjunctiveQueryActiveDomainTests
