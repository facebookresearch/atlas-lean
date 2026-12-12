/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTermsAtLeastDistinctSumsetCardGeZMod
import Mathlib.Data.ZMod.Basic

open MetaMathlibExt
open scoped Pointwise

namespace MathlibExtTest.Combinatorics.Additive.SumsetsMinimumDistinctTermsAtLeastDistinctSumsetCardGeZMod

-- Below the cap: `|3^(≥ 2) {0, 1, 3}| ≥ 3 * 2 - 2 * 1 + 1 = 5` in `ZMod 7`.
example : 5 ≤ (atLeastDistinctSumset 3 2 ({0, 1, 3} : Finset (ZMod 7))).card := by
  have hcard : ({0, 1, 3} : Finset (ZMod 7)).card = 3 := by decide
  have h := (atLeastDistinctSumset_card_ge_zmod (p := 7) (by decide)).1 {0, 1, 3} (by decide) 2 3
    (by omega) (by omega) (by omega)
  rw [hcard] at h
  simpa using h

-- At the cap: in `ZMod 5`, `3 * 3 - 2 * 1 + 1 = 8 ≥ 5`, so `3^(≥ 2) {0, 1, 2, 3}` is everything.
example : (atLeastDistinctSumset 3 2 ({0, 1, 2, 3} : Finset (ZMod 5))).card = 5 := by
  have hcard : ({0, 1, 2, 3} : Finset (ZMod 5)).card = 4 := by decide
  have h := (atLeastDistinctSumset_card_ge_zmod Nat.prime_five).1 {0, 1, 2, 3} (by decide) 2 3
    (by omega) (by omega) (by omega)
  rw [hcard] at h
  refine le_antisymm ?_ (by simpa using h)
  exact (Finset.card_le_univ _).trans_eq (ZMod.card 5)

-- With `r = h` the bound is the Dias da Silva–Hamidoune bound for sums of distinct terms:
-- `|2^∧ A| ≥ min(p, 2 |A| - 3)`.
example {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) (hA : 2 ≤ A.card) :
    min p (2 * A.card - 3) ≤ (restrictedSumset 2 A).card := by
  have hA' : A.Nonempty := Finset.card_pos.mp (by omega)
  have h := (atLeastDistinctSumset_card_ge_zmod hp).1 A hA' 2 2 (by omega) hA le_rfl
  rw [atLeastDistinctSumset_eq_nsmul_add_restrictedSumset A hA' 2 2 (by omega) hA le_rfl,
    Nat.sub_self, zero_nsmul, zero_add] at h
  have e : 2 * (A.card - 1) - 2 * (2 - 1) + 1 = 2 * A.card - 3 := by omega
  rwa [e] at h

-- Sharpness: some three-element subset of `ZMod 7` has `|3^(≥ 2) A| = 5`.
example : ∃ A : Finset (ZMod 7), A.card = 3 ∧ (atLeastDistinctSumset 3 2 A).card = 5 :=
  (atLeastDistinctSumset_card_ge_zmod (p := 7) (by decide)).2 3 2 3 (by omega) (by omega)
    (by omega) (by omega) (by omega)

-- Sharpness at the boundary `h (k - 1) - r (r - 1) + 1 = p`: a three-element subset of `ZMod 7`
-- with `|4^(≥ 2) A| = 4 * 2 - 2 * 1 + 1 = 7`.
example : ∃ A : Finset (ZMod 7), A.card = 3 ∧ (atLeastDistinctSumset 4 2 A).card = 7 :=
  (atLeastDistinctSumset_card_ge_zmod (p := 7) (by decide)).2 3 2 4 (by omega) (by omega)
    (by omega) (by omega) (by omega)

-- The extremal set `{0, 1, 2}` attains `5` in `ZMod 7`.
example : (atLeastDistinctSumset 3 2 ({0, 1, 2} : Finset (ZMod 7))).card = 5 := by decide

end MathlibExtTest.Combinatorics.Additive.SumsetsMinimumDistinctTermsAtLeastDistinctSumsetCardGeZMod
