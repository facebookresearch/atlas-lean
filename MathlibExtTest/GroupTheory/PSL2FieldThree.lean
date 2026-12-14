/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.DicksonPGL2Wild

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- `PSL₂(ZMod 3)` is isomorphic to `A₄`. -/
example :
    Nonempty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3) ≃* alternatingGroup (Fin 4)) :=
  MetaMathlibExt.Dickson.nonempty_projectiveSpecialLinearGroup_fin_two_mulEquiv_alternatingGroup_four
    (ZMod 3) (Nat.card_zmod 3)
