/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PebblingCycleFourParity

/-! Boundary cases and response moves for parity on the four-cycle. -/

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

private abbrev cycle := SimpleGraph.cycleGraph 4

example : IsP (pebblingGame cycle 1) ![0, 0, 0, 0] :=
  (pebbling_cycleFour_isP_iff_even _ (Or.inl (by unfold C4PatternAABBHat; decide))).2
    (Nat.even_iff.mpr (by decide))

example : IsP (pebblingGame cycle 1) ![1, 1, 0, 0] :=
  (pebbling_cycleFour_isP_iff_even _ (Or.inl (by unfold C4PatternAABBHat; decide))).2
    (Nat.even_iff.mpr (by decide))

example : ¬ IsP (pebblingGame cycle 1) ![3, 0, 0, 0] :=
  fun h => (by decide : ¬ (∑ i, (![3, 0, 0, 0] : Fin 4 → ℕ) i) % 2 = 0)
    (Nat.even_iff.mp
      ((pebbling_cycleFour_isP_iff_even _ (Or.inl (by unfold C4PatternAABBHat; decide))).1 h))

example : ¬ IsP (pebblingGame cycle 1) ![0, 1, 0, 2] :=
  fun h => (by decide : ¬ (∑ i, (![0, 1, 0, 2] : Fin 4 → ℕ) i) % 2 = 0)
    (Nat.even_iff.mp
      ((pebbling_cycleFour_isP_iff_even _ (Or.inr (by unfold C4PatternABAC; decide))).1 h))

example : IsP (pebblingGame cycle 1) ![2, 2, 0, 0] :=
  (pebbling_cycleFour_isP_iff_even _ (Or.inl (by unfold C4PatternAABBHat; decide))).2
    (Nat.even_iff.mpr (by decide))

example : IsP (pebblingGame cycle 1) ![1, 0, 1, 2] :=
  (pebbling_cycleFour_isP_iff_even _ (Or.inr (by unfold C4PatternABAC; decide))).2
    (Nat.even_iff.mpr (by decide))

example : IsP (pebblingGame cycle 1) ![0, 4, 0, 2] :=
  (pebbling_cycleFour_isP_iff_even _ (Or.inr (by unfold C4PatternABAC; decide))).2
    (Nat.even_iff.mpr (by decide))

example : IsP (pebblingGame cycle 1) ![0, 0, 0, 0] :=
  pebbling_cycleFour_isP_of_modFourABABHat _ (by unfold C4ModFourABABHat; decide)

-- Same source: the first move is 0 → 1 and the reply is 0 → 3.
example : ![2, 1, 0, 0] ∈ pebblingMoves cycle 1 ![4, 0, 0, 0] ∧
    ![0, 1, 0, 1] ∈ pebblingMoves cycle 1 ![2, 1, 0, 0] ∧
    IsP (pebblingGame cycle 1) ![0, 1, 0, 1] :=
  ⟨(mem_pebblingMoves _ _ _ _).2 ⟨0, 1, by decide, by decide, by decide⟩,
    (mem_pebblingMoves _ _ _ _).2 ⟨0, 3, by decide, by decide, by decide⟩,
    pebbling_cycleFour_isP_of_modFourABABHat _ (by unfold C4ModFourABABHat; decide)⟩

-- Opposite source: the first move is 0 → 3 and the reply is 2 → 1.
example : ![1, 0, 7, 1] ∈ pebblingMoves cycle 1 ![3, 0, 7, 0] ∧
    ![1, 1, 5, 1] ∈ pebblingMoves cycle 1 ![1, 0, 7, 1] ∧
    IsP (pebblingGame cycle 1) ![1, 1, 5, 1] :=
  ⟨(mem_pebblingMoves _ _ _ _).2 ⟨0, 3, by decide, by decide, by decide⟩,
    (mem_pebblingMoves _ _ _ _).2 ⟨2, 1, by decide, by decide, by decide⟩,
    pebbling_cycleFour_isP_of_modFourABABHat _ (by unfold C4ModFourABABHat; decide)⟩

-- The move 0 → 3 wraps the receiver's residue from three to zero.
example : ¬ IsP (pebblingGame cycle 1) ![3, 0, 1, 3] ∧
    ![1, 0, 1, 4] ∈ pebblingMoves cycle 1 ![3, 0, 1, 3] ∧
    IsP (pebblingGame cycle 1) ![1, 0, 1, 4] :=
  ⟨pebbling_cycleFour_isN_of_modFourAABC _ (by unfold C4ModFourAABC; decide),
    (mem_pebblingMoves _ _ _ _).2 ⟨0, 3, by decide, by decide, by decide⟩,
    pebbling_cycleFour_isP_of_modFourABABHat _ (by unfold C4ModFourABABHat; decide)⟩

-- With witness 1 the witnessing pile is empty: its opposite must supply the move 3 → 0.
example : ¬ IsP (pebblingGame cycle 1) ![0, 0, 1, 2] ∧
    ![1, 0, 1, 0] ∈ pebblingMoves cycle 1 ![0, 0, 1, 2] ∧
    IsP (pebblingGame cycle 1) ![1, 0, 1, 0] :=
  ⟨pebbling_cycleFour_isN_of_modFourAABC _ (by unfold C4ModFourAABC; decide),
    (mem_pebblingMoves _ _ _ _).2 ⟨3, 0, by decide, by decide, by decide⟩,
    pebbling_cycleFour_isP_of_modFourABABHat _ (by unfold C4ModFourABABHat; decide)⟩
