/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.MirroredPreimages

/-! # Orientation and the empty word in mirrored preimages -/

open Cslib.Language

private def sample : Language Bool := {[false, true, true, false]}

-- The same input passes the first test and fails the second.
example : let w := [false, true]; w ++ w.reverse ∈ sample ∧ w.reverse ++ w ∉ sample := by
  refine ⟨rfl, ?_⟩
  change [true, false, false, true] ≠ [false, true, true, false]
  decide

example (L : Language Bool) : ([] : List Bool) ++ [].reverse ∈ L ↔ [] ∈ L := Iff.rfl

-- The closure result is about preimages, not the language of all even palindromes.
example {L : Language ℕ} (h : L.IsRegular) :
    Language.IsRegular {w : List ℕ | w ++ w.reverse ∈ L} ∧
      Language.IsRegular {w : List ℕ | w.reverse ++ w ∈ L} :=
  ⟨IsRegular.append_reverse_preimage h, IsRegular.reverse_append_preimage h⟩

#print axioms Cslib.Language.IsRegular.append_reverse_preimage
#print axioms Cslib.Language.IsRegular.reverse_append_preimage
