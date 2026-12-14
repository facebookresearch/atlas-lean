/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SumsetsMinimumDistinctTermsDiasDaSilvaHamidoune
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the Dias da Silva–Hamidoune theorem

The examples apply the bound where it fills all of `ZMod 7`, where it is attained by an
arithmetic progression in `ZMod 11`, and for `h = 1`, where it reduces to `|A| ≤ |A|` below `p`.

## References

* Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
  Article A12, Theorem 2 (Dias da Silva–Hamidoune theorem).
-/

namespace MathlibExtTest.Combinatorics.Additive.SumsetsMinimumDistinctTermsDiasDaSilvaHamidoune

open MetaMathlibExt

/-- Sums of three distinct elements of a five-element subset of `ZMod 7` cover `ZMod 7`. -/
example : 7 ≤ (restrictedSumset 3 ({0, 1, 2, 3, 4} : Finset (ZMod 7))).card := by
  have := dias_da_silva_hamidoune (p := 7) (by norm_num) {0, 1, 2, 3, 4} (by decide) 3
    (by norm_num) (by decide)
  simpa [show ({0, 1, 2, 3, 4} : Finset (ZMod 7)).card = 5 by decide] using this

/-- The bound `2k - 3` for sums of two distinct elements of `{0, 1, 2, 3}` in `ZMod 11`. -/
example : 5 ≤ (restrictedSumset 2 ({0, 1, 2, 3} : Finset (ZMod 11))).card := by
  have := dias_da_silva_hamidoune (p := 11) (by norm_num) {0, 1, 2, 3} (by decide) 2
    (by norm_num) (by decide)
  simpa [show ({0, 1, 2, 3} : Finset (ZMod 11)).card = 4 by decide] using this

/-- An arithmetic progression attains the bound. -/
example : (restrictedSumset 2 ({0, 1, 2, 3} : Finset (ZMod 11))).card = 2 * 4 - 2 ^ 2 + 1 := by
  decide

/-- For `h = 1` the bound reads `min(p, |A|) ≤ |A|`. -/
example {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) (hA : A.Nonempty) :
    min p A.card ≤ (restrictedSumset 1 A).card := by
  have := dias_da_silva_hamidoune hp A (hA := hA) 1 le_rfl (Finset.card_pos.2 hA)
  have hk : A.card - 1 + 1 = A.card := by
    have := Finset.card_pos.2 hA
    omega
  rwa [one_mul, one_pow, hk] at this

end MathlibExtTest.Combinatorics.Additive.SumsetsMinimumDistinctTermsDiasDaSilvaHamidoune
