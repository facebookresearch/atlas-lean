/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralPellBisectorsNegPellFDvdIff
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.NumberTheory.GeneralPellBisectorsNegPellFDvdIff

open MetaMathlibExt

private theorem negativePellTwo : ∃ x y : ℤ, x ^ 2 - (2 : ℕ) * y ^ 2 = -1 :=
  ⟨1, 1, by norm_num⟩

private theorem negativePellFive : ∃ x y : ℤ, x ^ 2 - (5 : ℕ) * y ^ 2 = -1 :=
  ⟨2, 1, by norm_num⟩

-- Values of the first coordinates for the powers of `1 + √2`.
example : negPellF 2 2 = 3 ∧ negPellF 2 3 = 7 ∧ negPellF 2 4 = 17 ∧ negPellF 2 6 = 99 := by
  have h₂ := negPell_succ 2 1
  norm_num [negPellFund_two.1, negPellFund_two.2, negPellF_two_one.1, negPellF_two_one.2] at h₂
  have h₃ := negPell_succ 2 2
  norm_num [negPellFund_two.1, negPellFund_two.2, h₂.1, h₂.2] at h₃
  have h₄ := negPell_succ 2 3
  norm_num [negPellFund_two.1, negPellFund_two.2, h₃.1, h₃.2] at h₄
  have h₅ := negPell_succ 2 4
  norm_num [negPellFund_two.1, negPellFund_two.2, h₄.1, h₄.2] at h₅
  have h₆ := negPell_succ 2 5
  norm_num [negPellFund_two.1, negPellFund_two.2, h₅.1, h₅.2] at h₆
  exact ⟨h₂.1, h₃.1, h₄.1, h₆.1⟩

-- `f_1 = 1` divides every term: the `d = 2`, `n = 1` case.
example : negPellF 2 1 ∣ negPellF 2 4 :=
  (negPellF_dvd_iff 2 (by decide) negativePellTwo 4 1 (by decide) (by decide)).2
    (Or.inl ⟨rfl, rfl⟩)

-- `3 = f_2` divides `f_6 = 99`: `2 ∣ 6` with `6 / 2 = 3` odd.
example : negPellF 2 2 ∣ negPellF 2 6 :=
  (negPellF_dvd_iff 2 (by decide) negativePellTwo 6 2 (by decide) (by decide)).2
    (Or.inr ⟨by decide, by decide⟩)

-- `3 = f_2` does not divide `f_4 = 17`: `4 / 2 = 2` is even.
example : ¬negPellF 2 2 ∣ negPellF 2 4 := by
  intro h
  have hiff := (negPellF_dvd_iff 2 (by decide) negativePellTwo 4 2 (by decide) (by decide)).1 h
  exact absurd hiff (by decide)

-- `7 = f_3` does not divide `f_5`: `3 ∤ 5`.
example : ¬negPellF 2 3 ∣ negPellF 2 5 := by
  intro h
  have hiff := (negPellF_dvd_iff 2 (by decide) negativePellTwo 5 3 (by decide) (by decide)).1 h
  exact absurd hiff (by decide)

-- For `d = 5`, `f_1` divides `f_3`: `1 ∣ 3` with `3 / 1 = 3` odd.
example : negPellF 5 1 ∣ negPellF 5 3 :=
  (negPellF_dvd_iff 5 (by decide) negativePellFive 3 1 (by decide) (by decide)).2
    (Or.inr ⟨by decide, by decide⟩)

end MathlibExtTest.NumberTheory.GeneralPellBisectorsNegPellFDvdIff
