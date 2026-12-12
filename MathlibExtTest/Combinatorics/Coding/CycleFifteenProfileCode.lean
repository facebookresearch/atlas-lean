/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.CycleFifteenProfileCode

/-!
# Checks for the fifteen-cycle certificate

The first product yields nine more words than two ordinary concatenated blocks. The zero,
one and ten squarings below check the length, the cardinality, and the exact root exponent.
-/

namespace MathlibExtTest.Combinatorics.Coding.CycleFifteenProfileCode

open MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
open MathlibExt.Combinatorics.Coding.CycleGraphCode

example : ∃ C : Finset (Fin 4 → ZMod 15), IsCycleCode 15 C ∧ C.card = 2842 :=
  fifteenCycleCode_of_squaring 0

example : bpzC15Pi1.star bpzC15Pi1 = ⟨8076973, 16998, 8076964, 8025970⟩ := by decide

example : ∃ C : Finset (Fin 8 → ZMod 15), IsCycleCode 15 C ∧ C.card = 2842 ^ 2 + 9 :=
  fifteenCycleCode_of_squaring 1

example : ∃ C : Finset (Fin 4096 → ZMod 15), IsCycleCode 15 C ∧
    C.card = (bpzProfileSquareIter 10 bpzC15Pi1).code.toNat := bpz2026CycleFifteenConstruction

example :
    ENNReal.rpow (bpzC15Pi1024.code.toNat : ENNReal) (1 / 4096) ≤ shannonCapacityCycle 15 := by
  simpa only [one_div] using bpz2026CycleFifteenLowerBound

-- Bracket the achieved root rate (not the unknown capacity) using integer comparisons alone.
example : let c := bpzC15Pi1024.code.toNat
    73016005 ^ 4096 < c * 10000000 ^ 4096 ∧ c * 10000000 ^ 4096 < 73016006 ^ 4096 := by
  decide +kernel

end MathlibExtTest.Combinatorics.Coding.CycleFifteenProfileCode
