/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.Datalog.NonMonotone

/-!
# Tests for non-monotone queries and Datalog

The negation of a relation, which returns the tuples not in it, is not monotone, so no Datalog
query expresses it; and 2-colorability of the edge relation `0` is not expressible.
-/

open Cslib.Databases.Datalog

namespace CSLibExtTest.Databases.Datalog.NonMonotoneTests

example : ¬ ∃ (P : Program) (R : ℕ), ∀ D : Set Fact,
    {t : List ℕ | (0, t) ∉ D} = {t | (R, t) ∈ P.minModel D} :=
  not_expressible_of_not_monotone.1 _ ⟨∅, {(0, [])}, Set.empty_subset _, fun h => by
    have := h (show ([] : List ℕ) ∈ {t : List ℕ | (0, t) ∉ (∅ : Set Fact)} from fun h => h)
    exact this rfl⟩

example : ¬ ∃ (P : Program) (R : ℕ), ∀ D, twoColorable 0 D = {t | (R, t) ∈ P.minModel D} :=
  not_expressible_of_not_monotone.2 0

end CSLibExtTest.Databases.Datalog.NonMonotoneTests
