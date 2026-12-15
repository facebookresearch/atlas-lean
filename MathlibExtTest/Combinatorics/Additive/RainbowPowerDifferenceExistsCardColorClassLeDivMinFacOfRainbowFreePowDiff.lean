/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceExistsCardColorClassLeDivMinFacOfRainbowFreePowDiff

/-! # Tests for small color classes in rainbow-free 3-colorings modulo an odd integer -/

open MetaMathlibExt

-- The exponent `k = 1`, outside the source's `k ≥ 2`: on `ZMod 5` the coloring `(0, 1, 2, 2, 1)`
-- uses every color and has no rainbow solution of `x - y = z`.
private def col : ZMod 5 → Fin 3 := ![0, 1, 2, 2, 1]

private theorem col_surjective : Function.Surjective col := by decide

private theorem col_rainbowFree :
    ∀ x y z : ZMod 5, x - y = z ^ 1 → ¬ (col x ≠ col y ∧ col y ≠ col z ∧ col x ≠ col z) := by
  decide

private theorem minFac_five : Nat.minFac 5 = 5 := (by norm_num : Nat.Prime 5).minFac_eq

example : ∃ i : Fin 3, Nat.card {a : ZMod 5 // col a = i} ≤ 5 / Nat.minFac 5 :=
  exists_card_colorClass_le_div_minFac_of_rainbowFree_powDiff 5 1 (by decide) col col_surjective
    col_rainbowFree

-- The class of color `0` attains the bound `5 / 5 = 1`.
example : Nat.card {a : ZMod 5 // col a = 0} = 5 / Nat.minFac 5 := by
  rw [minFac_five, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

-- For an odd prime `p` the bound is `p / p = 1`, as in the singleton-class corollary
-- `exists_card_colorClass_eq_one_of_rainbowFree_powDiff`.
example (p k : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p → Fin 3)
    (hc : Function.Surjective c)
    (hrf : ∀ x y z : ZMod p, x - y = z ^ k → ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z)) :
    ∃ i : Fin 3, Nat.card {a : ZMod p // c a = i} ≤ 1 := by
  have h := exists_card_colorClass_le_div_minFac_of_rainbowFree_powDiff p k
    (hp.out.odd_of_ne_two hp2) c hc hrf
  rwa [hp.out.minFac_eq, Nat.div_self hp.out.pos] at h
