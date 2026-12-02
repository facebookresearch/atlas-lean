/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.ImmuneExistence

@[expose] public section

/-!
# Tests for the existence of an immune set

An immune set is infinite, is not recursively enumerable, and is the complement of no
recursively enumerable set whose complement is computable.
-/

set_option autoImplicit false

open Cslib.Decidability

namespace CSLibExtTest.Computability.Decidability

-- Some immune set exists, and it is infinite.
example : ∃ P : ℕ → Prop, Set.Infinite {n | P n} :=
  let ⟨P, hP⟩ := Cslib.ImmuneSetExistenceWanted.immune_exists
  ⟨P, hP.1⟩

-- An immune set is not recursively enumerable.
example : ∃ P : ℕ → Prop, ¬ REPred P :=
  let ⟨P, hP⟩ := Cslib.ImmuneSetExistenceWanted.immune_exists
  ⟨P, immune_not_re hP⟩

end CSLibExtTest.Computability.Decidability
