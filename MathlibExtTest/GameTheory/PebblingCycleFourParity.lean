/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PebblingCycleFourParity
import Mathlib.Tactic.FinCases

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

-- A family of winning moves: leave a single pile of size 12k+1, an AAAB P-position.
example (k : ℕ) : ¬ IsP (pebblingGame cycle 1) ![2, 12 * k, 0, 0] := by
  intro hp
  let q : Fin 4 → ℕ := ![0, 12 * k + 1, 0, 0]
  apply (isP_iff _ _).1 hp q
  · apply (mem_pebblingMoves _ _ _ _).2
    refine ⟨0, 1, by decide, by change 2 ≤ 2; decide, ?_⟩
    funext i
    fin_cases i <;> rfl
  · apply pebbling_cycleFour_isP_of_modFourABACHat
    · refine Or.inr (Or.inr ⟨2, ?_, ?_, ?_⟩) <;> simp [q, Nat.ModEq]; omega
    · exact ⟨0, by rfl, by change (12 * k + 1) % 4 = (0 + 1) % 4; omega⟩

-- An AABC position with the exceptional (2,1) source pair: the receiver can echo the move.
example : IsP (pebblingGame cycle 1) ![2, 4, 1, 0] ∧
    ![0, 5, 1, 0] ∈ pebblingMoves cycle 1 ![2, 4, 1, 0] ∧
    ![1, 3, 1, 0] ∈ pebblingMoves cycle 1 ![0, 5, 1, 0] ∧
    IsP (pebblingGame cycle 1) ![1, 3, 1, 0] :=
  ⟨pebbling_cycleFour_isP_of_modFourABACHat _ (Or.inr (Or.inl (by unfold C4PatternAABC; decide)))
      (by unfold C4ModFourABACHat; decide),
    (mem_pebblingMoves _ _ _ _).2 ⟨0, 1, by decide, by decide, by decide⟩,
    (mem_pebblingMoves _ _ _ _).2 ⟨1, 0, by decide, by decide, by decide⟩,
    pebbling_cycleFour_isP_of_modFourABACHat _ (Or.inl (by unfold C4PatternABAB; decide))
      (by unfold C4ModFourABACHat; decide)⟩

-- With the (3,0) pair and an empty receiver, the other neighbor supplies the reply instead.
example : ![1, 1, 0, 4] ∈ pebblingMoves cycle 1 ![3, 0, 0, 4] ∧
    ![1, 1, 1, 2] ∈ pebblingMoves cycle 1 ![1, 1, 0, 4] ∧
    IsP (pebblingGame cycle 1) ![1, 1, 1, 2] :=
  ⟨(mem_pebblingMoves _ _ _ _).2 ⟨0, 1, by decide, by decide, by decide⟩,
    (mem_pebblingMoves _ _ _ _).2 ⟨3, 2, by decide, by decide, by decide⟩,
    pebbling_cycleFour_isP_of_modFourABACHat _ (Or.inr (Or.inr (by unfold C4PatternAAAB; decide)))
      (by unfold C4ModFourABACHat; decide)⟩

-- ABAC modulo four alone is not enough: a legal move from (2,0,1,0) ends play.
example : C4ModFourABACHat ![2, 0, 1, 0] ∧ ¬ IsP (pebblingGame cycle 1) ![2, 0, 1, 0] := by
  refine ⟨by unfold C4ModFourABACHat; decide, fun hp => ?_⟩
  apply (isP_iff _ _).1 hp ![0, 1, 1, 0]
  · exact (mem_pebblingMoves _ _ _ _).2 ⟨0, 1, by decide, by decide, by decide⟩
  · exact pebblingGame_isP_of_forall_le _ _ _ (by decide)

-- The opposite piles 1 and 3 differ by two modulo four. The pile at v_0 cannot move, so v_2
-- sends to v_1, reaching a P-position of Theorem 18.
example : ¬ IsP (pebblingGame cycle 1) ![1, 0, 3, 0] ∧
    ![1, 1, 1, 0] ∈ pebblingMoves cycle 1 ![1, 0, 3, 0] ∧
    IsP (pebblingGame cycle 1) ![1, 1, 1, 0] :=
  ⟨pebbling_cycleFour_isN_of_modFourABABHatCompl _
      (Or.inr (Or.inr (by unfold C4PatternAAAB; decide)))
      (by unfold C4ModFourABABHatCompl C4ModFourABABHat; decide),
    (mem_pebblingMoves _ _ _ _).2 ⟨2, 1, by decide, by decide, by decide⟩,
    pebbling_cycleFour_isP_of_modFourABACHat _ (Or.inr (Or.inr (by unfold C4PatternAAAB; decide)))
      (by unfold C4ModFourABACHat; decide)⟩

-- Both opposite pairs differ by odd amounts. From v_0 the winning receiver is v_3, one less than
-- its opposite modulo four; after the move 0 → 1 instead, the reply 1 → 0 ends play.
example : ¬ IsP (pebblingGame cycle 1) ![2, 1, 1, 0] ∧
    ![0, 1, 1, 1] ∈ pebblingMoves cycle 1 ![2, 1, 1, 0] ∧
    IsP (pebblingGame cycle 1) ![0, 1, 1, 1] ∧
    ![0, 2, 1, 0] ∈ pebblingMoves cycle 1 ![2, 1, 1, 0] ∧
    ¬ IsP (pebblingGame cycle 1) ![0, 2, 1, 0] :=
  ⟨pebbling_cycleFour_isN_of_modFourABABHatCompl _
      (Or.inr (Or.inl (by unfold C4PatternAABC; decide)))
      (by unfold C4ModFourABABHatCompl C4ModFourABABHat; decide),
    (mem_pebblingMoves _ _ _ _).2 ⟨0, 3, by decide, by decide, by decide⟩,
    pebblingGame_isP_of_forall_le _ _ _ (by decide),
    (mem_pebblingMoves _ _ _ _).2 ⟨0, 1, by decide, by decide, by decide⟩,
    fun hp => (isP_iff _ _).1 hp ![1, 0, 1, 0]
      ((mem_pebblingMoves _ _ _ _).2 ⟨1, 0, by decide, by decide, by decide⟩)
      (pebblingGame_isP_of_forall_le _ _ _ (by decide))⟩

-- The three mod-three classes are needed: (0, 0, 1, 1) lies outside them, has even total and is
-- not in Ŷ_abab, but no move is possible from it.
example : ¬ (C4PatternABAB ![0, 0, 1, 1] ∨ C4PatternAABC ![0, 0, 1, 1] ∨
      C4PatternAAAB ![0, 0, 1, 1]) ∧
    C4ModFourABABHatCompl ![0, 0, 1, 1] ∧ IsP (pebblingGame cycle 1) ![0, 0, 1, 1] :=
  ⟨by unfold C4PatternABAB C4PatternAABC C4PatternAAAB; decide,
    by unfold C4ModFourABABHatCompl C4ModFourABABHat; decide,
    pebblingGame_isP_of_forall_le _ _ _ (by decide)⟩

-- The even total is needed: (0, 0, 0, 1) lies in X_aaab and not in Ŷ_abab, but no move is
-- possible from it.
example : C4PatternAAAB ![0, 0, 0, 1] ∧ ¬ C4ModFourABABHat ![0, 0, 0, 1] ∧
    IsP (pebblingGame cycle 1) ![0, 0, 0, 1] :=
  ⟨by unfold C4PatternAAAB; decide, by unfold C4ModFourABABHat; decide,
    pebblingGame_isP_of_forall_le _ _ _ (by decide)⟩
