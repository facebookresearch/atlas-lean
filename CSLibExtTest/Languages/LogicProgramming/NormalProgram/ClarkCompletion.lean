/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.NormalProgram.ClarkCompletion

/-!
# Tests for the Clark completion

The value of `clark_completion` unfolds to the image of the atom set under the completion map.
-/

@[expose] public section

namespace CSLibExtTest.Languages.LogicProgramming.NormalProgram.ClarkCompletion

open Cslib.LogicProgramming WantedExt.Logic.ClarkCompletionWanted

open Classical in
/-- The completion of `P` over `A` is the image of `A` under the map sending an atom `a` to the
predicate `I ↦ (a ∈ I ↔ ∃ r ∈ P, r.head = a ∧ r.BodyHolds I)`. -/
example {α : Type} (P : NormalProgram α) (A : Finset α) (h : P.atoms ⊆ A) :
    (clark_completion P A h).1 =
      A.image fun a I => (a ∈ I ↔ ∃ r ∈ P, r.head = a ∧ r.BodyHolds I) :=
  rfl

end CSLibExtTest.Languages.LogicProgramming.NormalProgram.ClarkCompletion
