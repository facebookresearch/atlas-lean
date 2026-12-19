/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroupCard

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Over `𝔽₅`, the fourth roots of unity are all four units. -/
example : Nat.card (rootsOfUnity 4 (ZMod 5)) = 4 := by
  rw [FiniteField.card_rootsOfUnity_eq_gcd (by norm_num), ZMod.card]
  decide

/-- `|PSL₂(𝔽₅)| = |SL₂(𝔽₅)| / 2`. -/
example : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) =
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) / 2 := by
  rw [Matrix.card_projectiveSpecialLinearGroup le_rfl, ZMod.card,
    show Nat.gcd 2 (5 - 1) = 2 by decide]
