/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueries

/-!
# The active domain of a whole database

The set of data values that occur in any fact of a relational database, the domain over which
the answers of conjunctive queries with constants range.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The active domain of the whole database: values occurring in any database fact. -/
def databaseActiveDomain (D : DB) : Set ℕ :=
  {x | ∃ r : ℕ, ∃ row ∈ D r, x ∈ row}

end Cslib.Databases.ConjunctiveQueries.WithConstants
