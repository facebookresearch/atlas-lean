/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OlympicGamesNumerationSilverGamePPositions

/-!
# Tests for the silver game

Check the first Pell and Pell–Lucas candidates, compute legal moves at small heap sizes
from the public move rules, read off membership of `0`, `1`, `3` and `5` from the defining
hypothesis, and derive non-membership and absorption corollaries from the P-position
theorem on concrete instances.
-/

namespace MathlibExtTest.NumberTheory.OlympicGamesNumerationSilverGamePPositions

open MetaMathlibExt

local notation "α" => (1 + Real.sqrt 2)
local notation "β" => ((2 + Real.sqrt 2) / 2)

private theorem sqrt_two_bounds : (14 : ℝ) / 10 < Real.sqrt 2 ∧ Real.sqrt 2 < (15 : ℝ) / 10 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)⟩

private theorem alpha_values : beattySeq α 1 = 2 ∧ beattySeq α 2 = 4 ∧ beattySeq α 3 = 7 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [beattySeq, Int.floor_eq_iff] <;>
    constructor <;> linarith only [sqrt_two_bounds.1, sqrt_two_bounds.2]

private theorem beta_values : beattySeq β 1 = 1 ∧ beattySeq β 2 = 3 ∧ beattySeq β 3 = 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [beattySeq, Int.floor_eq_iff] <;>
    constructor <;> linarith only [sqrt_two_bounds.1, sqrt_two_bounds.2]

example : pellNumber 1 = 1 ∧ pellNumber 3 = 5 ∧ pellLucasSequence 2 = 3 ∧
    pellLucasSequence 4 = 17 := by decide

-- The first positive candidate is terminal: no move leaves heap 1.
example (m : ℕ) : ¬beattyOctalMove α β 1 m := by
  intro h
  obtain rfl : m = 0 := by have := beattyOctalMove_lt h; omega
  obtain ⟨k, hk, hkk⟩ := (beattyOctalMove_zero_iff.mp h).2
  have hα2 : (2 : ℝ) < α := by linarith only [sqrt_two_bounds.1]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hge : (2 : ℝ) ≤ (k : ℝ) * α := by
    have hle := mul_le_mul_of_nonneg_right hk1 (show (0 : ℝ) ≤ α by positivity)
    linarith only [hle, hα2]
  have h2 : (2 : ℤ) ≤ ⌊(k : ℝ) * α⌋ := Int.le_floor.mpr (by exact_mod_cast hge)
  rw [beattySeq] at hkk
  omega

-- Absorption witnesses into `S`: heaps 2 and 4 lie outside `S` and move to heap 0.
example : beattyOctalMove α β 2 0 :=
  beattyOctalMove_zero_iff.mpr ⟨by decide, 1, by decide, alpha_values.1⟩

example : beattyOctalMove α β 4 0 :=
  beattyOctalMove_zero_iff.mpr ⟨by decide, 2, by decide, alpha_values.2.1⟩

-- Legal moves from candidates in `S`, used below with stability to exclude heaps 2 and 4.
example : beattyOctalMove α β 3 2 :=
  (beattyOctalMove_pos_iff (by decide)).mpr ⟨by decide, 1, by decide, beta_values.1⟩

example : beattyOctalMove α β 5 4 :=
  (beattyOctalMove_pos_iff (by decide)).mpr ⟨by decide, 1, by decide, beta_values.1⟩

example : beattyOctalMove α β 5 2 :=
  (beattyOctalMove_pos_iff (by decide)).mpr ⟨by decide, 2, by decide, beta_values.2.1⟩

example (P : Set ℕ)
    (hP : ∀ x, x ∈ P ↔
      x = 0 ∨ ∃ k, x = pellNumber (2 * k + 1) ∨ x = pellLucasSequence (2 * k + 2)) :
    0 ∈ P ∧ 1 ∈ P ∧ 3 ∈ P ∧ 5 ∈ P := by
  refine ⟨(hP 0).mpr (Or.inl rfl), (hP 1).mpr (Or.inr ⟨0, Or.inl rfl⟩), ?_, ?_⟩
  · exact (hP 3).mpr (Or.inr ⟨0, Or.inr rfl⟩)
  · exact (hP 5).mpr (Or.inr ⟨1, Or.inl rfl⟩)

-- Stability at heap 3 forces heap 2 out of the P-positions.
example (P : Set ℕ)
    (hP : ∀ x, x ∈ P ↔
      x = 0 ∨ ∃ k, x = pellNumber (2 * k + 1) ∨ x = pellLucasSequence (2 * k + 2)) :
    2 ∉ P := by
  have h3 : 3 ∈ P := (hP 3).mpr (Or.inr ⟨0, Or.inr rfl⟩)
  have hmove : beattyOctalMove α β 3 2 :=
    (beattyOctalMove_pos_iff (by decide)).mpr ⟨by decide, 1, by decide, beta_values.1⟩
  exact (silverGame_pPositions P hP).1 3 2 h3 hmove

-- Stability at heap 5 forces heap 4 out of the P-positions.
example (P : Set ℕ)
    (hP : ∀ x, x ∈ P ↔
      x = 0 ∨ ∃ k, x = pellNumber (2 * k + 1) ∨ x = pellLucasSequence (2 * k + 2)) :
    4 ∉ P := by
  have h5 : 5 ∈ P := (hP 5).mpr (Or.inr ⟨1, Or.inl rfl⟩)
  have hmove : beattyOctalMove α β 5 4 :=
    (beattyOctalMove_pos_iff (by decide)).mpr ⟨by decide, 1, by decide, beta_values.1⟩
  exact (silverGame_pPositions P hP).1 5 4 h5 hmove

-- Absorption at heap 4: some move reaches the P-positions.
example (P : Set ℕ)
    (hP : ∀ x, x ∈ P ↔
      x = 0 ∨ ∃ k, x = pellNumber (2 * k + 1) ∨ x = pellLucasSequence (2 * k + 2)) :
    ∃ y, beattyOctalMove α β 4 y ∧ y ∈ P := by
  have h5 : 5 ∈ P := (hP 5).mpr (Or.inr ⟨1, Or.inl rfl⟩)
  have hmove : beattyOctalMove α β 5 4 :=
    (beattyOctalMove_pos_iff (by decide)).mpr ⟨by decide, 1, by decide, beta_values.1⟩
  have h4 : 4 ∉ P := (silverGame_pPositions P hP).1 5 4 h5 hmove
  exact (silverGame_pPositions P hP).2 4 h4

-- The witness above can be the empty heap.
example (P : Set ℕ)
    (hP : ∀ x, x ∈ P ↔
      x = 0 ∨ ∃ k, x = pellNumber (2 * k + 1) ∨ x = pellLucasSequence (2 * k + 2)) :
    beattyOctalMove α β 4 0 ∧ 0 ∈ P :=
  ⟨beattyOctalMove_zero_iff.mpr ⟨by decide, 2, by decide, alpha_values.2.1⟩,
    (hP 0).mpr (Or.inl rfl)⟩

end MathlibExtTest.NumberTheory.OlympicGamesNumerationSilverGamePPositions
