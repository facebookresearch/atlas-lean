/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.RandomBinaryGeneratorDistance

namespace Cslib.CodingTheory

-- At target distance zero, separation is vacuous for the zero generator, but full rank fails.
example : let G : Matrix (Fin 1) (Fin 1) (ZMod 2) := 0
    (∀ x y : Fin 1 → ZMod 2, x ≠ y →
      0 ≤ hammingDist (LinearCode.encode G x) (LinearCode.encode G y)) ∧ G.rank ≠ 1 := by
  dsimp only
  exact ⟨fun _ _ _ ↦ Nat.zero_le _, by simp⟩

-- Exactly one of the two one-entry generators satisfies the joint event at distance zero.
example : let good : Set (Matrix (Fin 1) (Fin 1) (ZMod 2)) := {G |
    G.rank = 1 ∧ (∀ x y : Fin 1 → ZMod 2, x ≠ y →
      0 ≤ hammingDist (LinearCode.encode G x) (LinearCode.encode G y)) ∧
      (0 : ℕ∞) ≤ (LinearCode.ofGenerator G).minDist}
    (Nat.card good : ℝ) / 2 = 1 / 2 := by
  dsimp only
  have hs : {G : Matrix (Fin 1) (Fin 1) (ZMod 2) | G.rank = 1 ∧
      (∀ x y : Fin 1 → ZMod 2, x ≠ y →
        0 ≤ hammingDist (LinearCode.encode G x) (LinearCode.encode G y)) ∧
      (0 : ℕ∞) ≤ (LinearCode.ofGenerator G).minDist} = {1} := by
    ext G
    have h01 : ∀ A : Matrix (Fin 1) (Fin 1) (ZMod 2), A = 0 ∨ A = 1 := by decide
    rcases h01 G with rfl | rfl <;> simp
  rw [hs]
  simp

end Cslib.CodingTheory
