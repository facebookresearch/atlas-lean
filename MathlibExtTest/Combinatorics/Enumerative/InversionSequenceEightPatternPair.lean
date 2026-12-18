/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.InversionSequenceEightPatternPair
import MathlibExt.Combinatorics.Enumerative.MotzkinTriangle

/-! # Equal counts, distinct avoider classes -/

namespace MathlibExtTest.EightPatternPair

open MetaMathlibExt PowerSeries

private abbrev family (p : Fin 3 → ℕ) : Set (Fin 3 → ℕ) :=
  {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], p}

-- Swapping the monotone tail after the tight entry 4 swaps the forbidden triple.
private def down : Fin 7 → ℕ := ![0, 0, 1, 1, 4, 3, 2]
private def up : Fin 7 → ℕ := ![0, 0, 1, 1, 4, 2, 3]

example : (∀ i, down i ≤ i) ∧ InvSeqContainsPattern down ![2, 1, 0] ∧
    ∀ p ∈ family ![2, 0, 1], ¬ InvSeqContainsPattern down p := by
  simp only [family, Set.forall_mem_insert, Set.forall_mem_singleton,
    invSeqContainsPattern_iff_exists_indices, InvSeqPatternSameOrder]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

example : (∀ i, up i ≤ i) ∧ InvSeqContainsPattern up ![2, 0, 1] ∧
    ∀ p ∈ family ![2, 1, 0], ¬ InvSeqContainsPattern up p := by
  simp only [family, Set.forall_mem_insert, Set.forall_mem_singleton,
    invSeqContainsPattern_iff_exists_indices, InvSeqPatternSameOrder]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

-- Both conclusions are needed to specialize the radical formula to the second family.
example : 2 * X ^ 3 * (1 + X) * (X ^ 2 + 2 * X + 2) * invSeqAvoidGF (family ![2, 1, 0]) =
    1 - X ^ 2 - 4 * X ^ 3 - 7 * X ^ 4 - 5 * X ^ 5 - 2 * X ^ 6 -
      (1 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4) * motzkinSquareRoot := by
  obtain ⟨counts, formula⟩ := invSeq_wilf_eight_201_210_and_gf
  have eqn : invSeqAvoidGF (family ![2, 0, 1]) = invSeqAvoidGF (family ![2, 1, 0]) := by
    unfold invSeqAvoidGF; change invSeqAvoidCount (family ![2, 0, 1]) =
      invSeqAvoidCount (family ![2, 1, 0]) at counts; rw [counts]
  rw [← eqn]; apply formula _ motzkinSquareRoot_isSquareRoot.2
  rw [pow_two, motzkinSquareRoot_isSquareRoot.1, motzkinDiscriminant, map_one]; rfl

end MathlibExtTest.EightPatternPair
