/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.Datalog.LeastFixpoint

/-!
# Tests for least model equals least fixpoint

For the empty program every relation is a non-head relation, so the minimum model of a finite
input is a fixpoint of `T_P` and is reached after zero iterations.
-/

open Cslib.Databases.Datalog

namespace CSLibExtTest.Databases.Datalog.LeastFixpointTests

example (I : Finset Fact) : Program.T [] (Program.minModel [] ↑I) = Program.minModel [] ↑I :=
  ((Program.minModel_eq_lfp_T [] (I := I) (by simp [Program.IsIDB])).1.1).2

example (I : Finset Fact) (A : List ℕ) (hA : ∀ f ∈ I, ∀ c ∈ f.2, c ∈ A) :
    (Program.T [])^[(Program.possibleIDB [] A).card] ↑I = Program.minModel [] ↑I :=
  (Program.minModel_eq_lfp_T [] (I := I) (by simp [Program.IsIDB])).2.2
    (by simp [Program.Safe]) A hA (by simp) _ le_rfl

end CSLibExtTest.Databases.Datalog.LeastFixpointTests
