/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BeattyChromaticNim
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.ChromaticNim Real

namespace MathlibExtTest.GameTheory.BeattyChromaticNim

private abbrev red (z : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ ⌊(k : ℝ) * (goldenRatio + 1)⌋₊ = z

-- The smallest nonzero pair (and its swap) for the irrational upper slope φ+1.
example : Loses red 1 2 ∧ Loses red 2 1 ∧ Loses red 0 0 := by
  have hφ := one_lt_goldenRatio
  have hb : 2 < goldenRatio + 1 := by linarith
  have hi : Irrational (goldenRatio + 1) := by simpa using goldenRatio_irrational.add_natCast 1
  have recip (a : ℝ) (ha : 1 < a) (hsq : a ^ 2 = a + 1) : a⁻¹ + (a + 1)⁻¹ = 1 := by
    field_simp [show a ≠ 0 by linarith, show a + 1 ≠ 0 by linarith]
    nlinarith
  have hs := recip goldenRatio hφ goldenRatio_sq
  have hA : ⌊goldenRatio⌋₊ = 1 := (Nat.floor_eq_iff goldenRatio_pos.le).mpr (by
    norm_num; exact ⟨hφ.le, goldenRatio_lt_two⟩)
  have hB : ⌊goldenRatio + 1⌋₊ = 2 := by rw [Nat.floor_add_one goldenRatio_pos.le, hA]
  refine ⟨(loses_iff_beatty_pair hb hi hs ..).mpr ⟨1, .inl ?_⟩,
    (loses_iff_beatty_pair hb hi hs ..).mpr ⟨1, .inr ?_⟩,
    (loses_iff_beatty_pair hb hi hs ..).mpr ⟨0, .inl ?_⟩⟩ <;> simp [hA, hB]

-- Unequal simultaneous reductions are legal from two green tops but not from a mixed pair.
-- This checks the rule itself, not just the classification of losing positions.
private abbrev redThree (z : ℕ) := 0 < z ∧ 3 ∣ z

example : Move redThree 5 4 1 3 ∧ ¬ Move redThree 6 4 1 3 ∧ Move redThree 6 4 1 4 := by
  refine ⟨.both (by decide) (by decide) (by decide) (by decide), ?_, .left (by decide)⟩
  intro h
  cases h with
  | both hx _ _ _ => exact hx (by decide)

-- Positions indexed by different blocks: at modulus 3, the fourth nonmultiple (5) pairs
-- with the fourth positive multiple (12). An empty heap paired with a nonempty one wins.
example : Loses redThree 5 12 ∧ ¬ Loses redThree 0 3 := by
  constructor <;> rw [loses_iff_integer_pair 3 (by decide) _ _ (by decide)]
  · exact .inr ⟨1, 2, by decide, by decide, rfl, rfl⟩
  · rintro (⟨_, he⟩ | ⟨n, t, ht, _, he, _⟩) <;> omega

end MathlibExtTest.GameTheory.BeattyChromaticNim
