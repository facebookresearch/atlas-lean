/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.Datalog.MinimumModel

/-!
# Tests for the minimum model of a Datalog program

The empty program is safe, every relation is a non-head relation, and so the minimum model of a
finite input is the input itself.
-/

open Cslib.Databases.Datalog

namespace CSLibExtTest.Databases.Datalog.MinimumModelTests

example (I : Finset Fact) (A : List ℕ) (hA : ∀ f ∈ I, ∀ c ∈ f.2, c ∈ A) (f : Fact) :
    f ∈ Program.minModel [] ↑I ↔ f ∈ I :=
  (Program.minModel_properties [] (by simp [Program.Safe]) I A hA (by simp)).2.2.2 f
    (by simp [Program.IsIDB])

end CSLibExtTest.Databases.Datalog.MinimumModelTests
