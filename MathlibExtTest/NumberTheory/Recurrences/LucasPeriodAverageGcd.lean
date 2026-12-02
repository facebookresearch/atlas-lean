/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage

/-! # Tests for nonintegral Lucas averages at indices sharing a factor with both parameters -/

namespace MathlibExtTest.LucasPeriodAverageGcd

open MetaMathlibExt

private abbrev params : LucasSequenceParams := ⟨3, -18, by decide⟩

-- The first three terms are 1, 3, and 27. Their sum is 31, which is not divisible by 3.
example : ¬ (3 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 3, lucasU params i := by
  have h₂ := lucasU_add_two params 0
  have h₃ := lucasU_add_two params 1
  norm_num [params, lucasU_zero, lucasU_one] at h₂
  norm_num [params, lucasU_one, h₂] at h₃
  have hIcc : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  have h12 : (1 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert h12, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  rw [lucasU_one, h₂, h₃]
  decide

example (hnd : IsNondegenerateLucasPair params.p params.q) :
    ¬ (3 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 3, lucasU params i :=
  not_dvd_lucasU_sum_of_gcd params hnd (by decide) 3 (by decide) (by decide)

end MathlibExtTest.LucasPeriodAverageGcd
