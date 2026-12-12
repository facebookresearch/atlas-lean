/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.Fintype.Perm
import MathlibExt.Combinatorics.Enumerative.BlockFountainAvoiders

/-! # Small block fountains and the adjacency requirement -/

namespace MathlibExtTest.BlockFountain

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

private instance {n : ℕ} (w : Equiv.Perm (Fin n)) : Decidable (HasVincular2143 w) := by
  unfold HasVincular2143
  infer_instance

-- Including the bare bottom row, there are five possible fountains of base width three.
example : Nat.card {r // IsBlockFountainAbove 0 3 r} = 5 := by
  obtain ⟨e⟩ := blockFountain_equiv_avoid_321_vincular2143 3 (by decide)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

-- In 24153 the entries 2, 1, 5, 3 form a classical 2143, but 2 and 1 are not adjacent.
private noncomputable def separatedPair : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective ![1, 3, 0, 4, 2] (by decide +kernel)

example : HasPattern separatedPair (![1, 0, 3, 2] : Fin 4 → Fin 4) ∧
    ¬ HasPattern separatedPair pat321 ∧ ¬ HasVincular2143 separatedPair := by decide +kernel

end MathlibExtTest.BlockFountain
