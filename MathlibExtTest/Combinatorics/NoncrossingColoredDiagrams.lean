/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.NoncrossingColoredDiagrams
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Crossing chords and a whole-chain move with a branch -/

namespace NoncrossingColoredDiagrams.Tests

example : ChordsCross (0 : Fin 4) 2 1 3 ∧ ¬ ChordsCross (0 : Fin 4) 1 1 3 := by
  simp only [ChordsCross, Fin.sbtw_iff]
  decide

-- Two colors joining the same pair of blocks may cross at the level of slots.
example : ChordsCross (slot (0 : Fin 2) (0 : Fin 2)) (slot (1 : Fin 2) (0 : Fin 2))
    (slot (0 : Fin 2) (1 : Fin 2)) (slot (1 : Fin 2) (1 : Fin 2)) := by
  simp only [ChordsCross, Fin.sbtw_iff]
  decide

-- A triangle's three successive boundary colors certify its clockwise face listing.
example (sides : SideColors 3 3) (h : ∀ i, sides s(i, finRotate 3 i) = some i) :
    FaceColors sides Finset.univ := by
  refine ⟨id, Function.injective_id, ?_, ?_, h⟩
  · simp
  · intro i j k hij hjk
    exact Fin.sbtw_iff.mpr (Or.inl ⟨hij, hjk⟩)

-- Before: 0 --red-- 1 --blue-- 2, with a green branch from 1 to 3.
-- After a right turn: 0 --blue-- 2 --red-- 1. The green edge is still 1--3,
-- not 2--3 as it would be after a global swap of vertices 1 and 2.
private def before : ColorMatchings 4 3 where
  act := ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 1 3]
  involutive := by
    intro c x
    fin_cases c <;> fin_cases x <;> rfl

private def afterTurn : ColorMatchings 4 3 where
  act := ![Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 1 3]
  involutive := by
    intro c x
    fin_cases c <;> fin_cases x <;> rfl

private theorem chain (x : Fin 4) : before.OnChain 0 1 0 x ↔ x ≠ 3 := by
  constructor
  · intro hx
    have closed : ∀ u v : Fin 4, u ≠ 3 →
        (before.act 0 u = v ∨ before.act 1 u = v) → v ≠ 3 := by decide +kernel
    induction hx with
    | refl => decide
    | tail _ step ih => exact closed _ _ ih step
  · intro hx
    have h1 : before.OnChain 0 1 0 1 := .single (Or.inl (by decide +kernel))
    have h2 : before.OnChain 0 1 0 2 := h1.tail (Or.inr (by decide +kernel))
    fin_cases x
    · exact .refl
    · exact h1
    · exact h2
    · exact (hx rfl).elim

example : before.TurnsTo afterTurn .right 0 1 0 ∧
    afterTurn.act 2 1 = 3 ∧ afterTurn.act 2 3 = 1 ∧ afterTurn.act 2 2 = 2 := by
  classical
  refine ⟨?_, by decide +kernel⟩
  intro c x
  simp only [chain]
  fin_cases c <;> fin_cases x <;> decide +kernel

end NoncrossingColoredDiagrams.Tests
