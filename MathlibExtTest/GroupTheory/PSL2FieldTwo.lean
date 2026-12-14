/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.DicksonPGL2Wild

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `PSL₂(ZMod 2)` is isomorphic to `S₃`. -/
example : Nonempty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 2) ≃* Equiv.Perm (Fin 3)) :=
  MetaMathlibExt.Dickson.nonempty_projectiveSpecialLinearGroup_fin_two_mulEquiv_perm_three
    (ZMod 2) (Nat.card_zmod 2)

/-- Hence `PSL₂(ZMod 2)` has order `6`. -/
example : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by
  obtain ⟨e⟩ :=
    MetaMathlibExt.Dickson.nonempty_projectiveSpecialLinearGroup_fin_two_mulEquiv_perm_three
      (ZMod 2) (Nat.card_zmod 2)
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl
