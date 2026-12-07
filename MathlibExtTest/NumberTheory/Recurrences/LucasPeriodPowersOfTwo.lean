/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodPowersOfTwo

/-! # Lucas sums and returns at moduli one and eight -/

open MetaMathlibExt

-- Exercise the public leastness statement, not an assertion that the period equals the modulus.
example (L : LucasSequenceParams) (h : IsNondegenerateLucasPair L.p L.q)
    (hp : Even L.p) (hq : Odd L.q) :
    (Odd (∑ i ∈ Finset.Icc 1 2, lucasU L i) ∧ ¬ (2 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 2, lucasU L i) ∧
      IsLeast {x | 1 ∣ x ∧ x ∈ lucasPeriodSet L} 1 ∧
      IsLeast {x | 8 ∣ x ∧ x ∈ lucasPeriodSet L} 8 := by
  obtain ⟨hs, hr⟩ := lucasU_sum_odd_of_even_p L h hp hq
  exact ⟨hs 2 rfl, hr 0, hr 3⟩

private abbrev pell : LucasSequenceParams := ⟨2, -1, by decide⟩

-- Independent arithmetic check: the first pair sums to 3, and the pair at step 8 returns to (0,1).
example : lucasU pell 1 + lucasU pell 2 = 3 ∧
    ¬ (2 : ℤ) ∣ lucasU pell 1 + lucasU pell 2 := by decide

example : lucasU pell 8 = 408 ∧ lucasU pell 9 = 985 ∧
    lucasU pell 8 ≡ 0 [ZMOD 8] ∧ lucasU pell 9 ≡ 1 [ZMOD 8] := by decide
