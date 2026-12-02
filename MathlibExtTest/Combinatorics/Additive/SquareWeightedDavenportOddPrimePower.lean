/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedDavenportOddPrimePower

/-! # Tests for the square-weighted Davenport bound at even powers of odd primes -/

namespace MetaMathlibExt

-- A term divisible by 9 is killed by the nonzero square weight 9 modulo 81.
example : (9 : ZMod 81) ∈ squareSet 81 ∧ (9 : ZMod 81) * 9 = 0 :=
  ⟨mem_squareSet_iff.mpr ⟨by decide, 3, by decide⟩, by decide⟩

-- Three unit terms equal to 1 initially sum to 3 modulo 9. Replacing the first
-- weight with 7 makes the sum zero; scaling the weights by 9 lifts it to modulus 81.
example : (1 + 1 + 1 : ZMod 9) ≠ 0 ∧ (7 + 1 + 1 : ZMod 9) = 0 ∧
    (63 : ZMod 81) ∈ squareSet 81 ∧ (9 : ZMod 81) ∈ squareSet 81 ∧
    (63 + 9 + 9 : ZMod 81) = 0 :=
  ⟨by decide, by decide, mem_squareSet_iff.mpr ⟨by decide, 12, by decide⟩,
    mem_squareSet_iff.mpr ⟨by decide, 3, by decide⟩, by decide⟩

-- Three terms equal to 3 cancel modulo 81 with all three weights equal to 9.
example : (9 : ZMod 81) ∈ squareSet 81 ∧ (9 * 3 + 9 * 3 + 9 * 3 : ZMod 81) = 0 :=
  ⟨mem_squareSet_iff.mpr ⟨by decide, 3, by decide⟩, by decide⟩

-- The following two computations check the length-four obstruction [1, 1, 3, 3]
-- modulo 9. Index 0 encodes an omitted term; the other indices encode nonzero squares.
private def squareOrZero : Fin 4 → ZMod 9 := ![0, 1, 4, 7]

example : ∀ x : ZMod 9, ∃ i : Fin 4, squareOrZero i = x ^ 2 := by decide

example : ∀ a b c d : Fin 4, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
    squareOrZero a + squareOrZero b + squareOrZero c * 3 + squareOrZero d * 3 ≠ 0 := by decide

-- The representative 7 (the square of 4 modulo 9) is included, but 16 is out of range.
example : 7 ∈ zmodWeightReps (squareSet 9) ∧ 16 ∉ zmodWeightReps (squareSet 9) :=
  ⟨mem_zmodWeightReps.mpr ⟨by decide, mem_squareSet_iff.mpr ⟨by decide, 4, by decide⟩⟩,
    fun h => (by decide : ¬ (16 : ℕ) < 9) (mem_zmodWeightReps.mp h).1⟩

-- Client of the bound at the smallest odd prime and smallest positive even exponent.
example : weightedDavenport (zmodWeightReps (squareSet (3 ^ 2))) (ZMod (3 ^ 2)) ≤ 5 :=
  weightedDavenport_squareSet_oddPrimePower_le_five 3 2 (by decide) ⟨1, rfl⟩ (by decide)
    ⟨1, rfl⟩

-- Modulo 9 the weight 1 kills the term 9. Modulo 225, the nonzero square 100
-- lifts that weight: its residue modulo 25 is zero, and it still kills the term.
example : (100 : ZMod 225) ∈ squareSet 225 ∧
    (ZMod.cast (100 : ZMod 225) : ZMod 9) = 1 ∧
    (ZMod.cast (100 : ZMod 225) : ZMod 25) = 0 ∧ (100 * 9 : ZMod 225) = 0 :=
  ⟨mem_squareSet_iff.mpr ⟨by decide, 100, by decide⟩, by decide, by decide, by decide⟩

-- Client at the square of 15, with two distinct prime-power components.
example : weightedDavenport (zmodWeightReps (squareSet 225)) (ZMod 225) = 5 :=
  weightedDavenport_squareSet_oddSquare 225 (by decide) ⟨112, rfl⟩ ⟨15, rfl⟩

end MetaMathlibExt
